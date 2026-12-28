; Memory, addressing and control-flow cases that C and Rust rarely produce.
; Pointers arrive 16-byte aligned with at least 16 valid bytes behind them.

%Pair = type { i8, i32, i16 }
@words = private constant [4 x i32] [i32 7, i32 -1, i32 65536, i32 9], align 4
@mixed = private constant <{ i8, [2 x i16], ptr }> <{ i8 5, [2 x i16] [i16 300, i16 -2], ptr @words }>, align 1

define i32 @overlapping_loads(ptr %p) {
  %a = load i32, ptr %p, align 4
  %q = getelementptr i8, ptr %p, i64 2
  %b = load i32, ptr %q, align 2
  %r = xor i32 %a, %b
  ret i32 %r
}

define i32 @store_bytes_load_word(ptr %p, i8 %x, i16 %y) {
  store i8 %x, ptr %p, align 1
  %q = getelementptr inbounds i8, ptr %p, i64 1
  store i16 %y, ptr %q, align 1
  %r = load i32, ptr %p, align 4
  ret i32 %r
}

define i64 @odd_width_store(ptr %p, i13 %x) {
  store i13 %x, ptr %p, align 2
  %r = load i64, ptr %p, align 8
  ret i64 %r
}

define i32 @struct_fields(ptr %p) {
  %f1 = getelementptr inbounds %Pair, ptr %p, i64 0, i32 1
  %f2 = getelementptr inbounds %Pair, ptr %p, i64 0, i32 2
  %a = load i32, ptr %f1, align 4
  %b = load i16, ptr %f2, align 2
  %c = sext i16 %b to i32
  %r = sub i32 %a, %c
  ret i32 %r
}

define i32 @stack_slot(i32 %x, i8 %i, i8 %v) {
  %s = alloca [4 x i8], align 4
  store i32 %x, ptr %s, align 4
  %k = and i8 %i, 3
  %q = getelementptr inbounds [4 x i8], ptr %s, i64 0, i8 %k
  store i8 %v, ptr %q, align 1
  %r = load i32, ptr %s, align 4
  ret i32 %r
}

define i32 @constant_table(i8 %i) {
  %k = and i8 %i, 3
  %e = zext i8 %k to i64
  %q = getelementptr inbounds [4 x i32], ptr @words, i64 0, i64 %e
  %r = load i32, ptr %q, align 4
  ret i32 %r
}

define i32 @constant_through_pointer() {
  %w = load ptr, ptr getelementptr inbounds (i8, ptr @mixed, i64 5), align 1
  %q = getelementptr inbounds i32, ptr %w, i64 2
  %a = load i32, ptr %q, align 4
  %h = load i16, ptr getelementptr inbounds (<{ i8, [2 x i16], ptr }>, ptr @mixed, i64 0, i32 1, i64 1), align 1
  %b = zext i16 %h to i32
  %r = add i32 %a, %b
  ret i32 %r
}

define i32 @pointer_select(ptr %p, ptr %q, i1 %c, i32 %x) {
  %s = alloca i32, align 4
  store i32 %x, ptr %s, align 4
  %a = select i1 %c, ptr %p, ptr %s
  %b = select i1 %c, ptr %s, ptr %q
  %v = load i32, ptr %b, align 4
  store i32 %v, ptr %a, align 4
  %r = load i32, ptr %s, align 4
  ret i32 %r
}

define i64 @pointer_difference(ptr %p, ptr %q) {
  %a = ptrtoint ptr %p to i64
  %b = ptrtoint ptr %q to i64
  %r = sub i64 %a, %b
  ret i64 %r
}

define i1 @pointer_order(ptr %p, ptr %q) {
  %r = icmp ult ptr %p, %q
  ret i1 %r
}

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)

define void @copy_variable(ptr %p, ptr %q, i64 %n) {
  call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %q, i64 %n, i1 false)
  ret void
}

define void @move_overlapping(ptr %p, i64 %n) {
  %q = getelementptr inbounds i8, ptr %p, i64 1
  call void @llvm.memmove.p0.p0.i64(ptr %q, ptr %p, i64 %n, i1 false)
  ret void
}

define void @set_variable(ptr %p, i8 %v, i64 %n) {
  call void @llvm.memset.p0.i64(ptr %p, i8 %v, i64 %n, i1 false)
  ret void
}

define i64 @copy_through_stack(ptr %p) {
  %s = alloca %Pair, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr %s, ptr %p, i64 12, i1 false)
  %q = getelementptr i8, ptr %s, i64 3
  %r = load i64, ptr %q, align 1
  ret i64 %r
}

define i32 @swapping_phis(i32 %a, i32 %b, i8 %n) {
entry:
  %k = and i8 %n, 7
  br label %loop
loop:
  %x = phi i32 [ %a, %entry ], [ %y, %loop ]
  %y = phi i32 [ %b, %entry ], [ %x, %loop ]
  %i = phi i8 [ 0, %entry ], [ %j, %loop ]
  %j = add i8 %i, 1
  %c = icmp ugt i8 %j, %k
  br i1 %c, label %done, label %loop
done:
  %r = sub i32 %x, %y
  ret i32 %r
}

define i32 @irreducible(i32 %a, i1 %c) {
entry:
  %k = and i32 %a, 15
  br i1 %c, label %left, label %right
left:
  %x = phi i32 [ %k, %entry ], [ %y2, %right ]
  %x2 = add i32 %x, 3
  %d = icmp ugt i32 %x2, 40
  br i1 %d, label %out, label %right
right:
  %y = phi i32 [ %k, %entry ], [ %x2, %left ]
  %y2 = shl i32 %y, 1
  %e = icmp ugt i32 %y2, 30
  br i1 %e, label %out, label %left
out:
  %r = phi i32 [ %x2, %left ], [ %y2, %right ]
  ret i32 %r
}

define i32 @nested_loops(i8 %a, i8 %b) {
entry:
  %m = and i8 %a, 3
  %l = and i8 %b, 3
  br label %outer
outer:
  %i = phi i8 [ 0, %entry ], [ %i2, %next ]
  %s = phi i32 [ 0, %entry ], [ %t, %next ]
  br label %inner
inner:
  %j = phi i8 [ 0, %outer ], [ %j2, %inner ]
  %t = phi i32 [ %s, %outer ], [ %t2, %inner ]
  %p = mul i8 %i, %j
  %w = zext i8 %p to i32
  %u = mul i32 %t, 3
  %t2 = add i32 %u, %w
  %j2 = add i8 %j, 1
  %c = icmp ult i8 %j, %l
  br i1 %c, label %inner, label %next
next:
  %i2 = add i8 %i, 1
  %d = icmp ult i8 %i, %m
  br i1 %d, label %outer, label %done
done:
  ret i32 %t2
}

define i8 @switch_shared_targets(i8 %x) {
entry:
  switch i8 %x, label %other [
    i8 0, label %low
    i8 1, label %low
    i8 -1, label %high
    i8 -128, label %other
  ]
low:
  %a = phi i8 [ 10, %entry ], [ 10, %entry ]
  ret i8 %a
high:
  ret i8 20
other:
  ret i8 %x
}

define i32 @wide_multiply(i32 %a, i32 %b) {
  %x = sext i32 %a to i128
  %y = sext i32 %b to i128
  %m = mul nsw i128 %x, %y
  %s = add i128 %m, 170141183460469231731687303715884105727
  %h = lshr i128 %s, 61
  %r = trunc i128 %h to i32
  ret i32 %r
}
