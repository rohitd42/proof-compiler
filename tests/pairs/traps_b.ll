define i32 @late_value(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i2, %body ]
  %r = phi i32 [ 0, %entry ], [ %r3, %body ]
  %go = icmp ult i32 %i, %n
  br i1 %go, label %body, label %out
body:
  %m = mul i32 %r, 3
  %r2 = xor i32 %m, %i
  %late = icmp eq i32 %i, 99
  %one = zext i1 %late to i32
  %r3 = add i32 %r2, %one
  %i2 = add i32 %i, 1
  br label %loop
out:
  ret i32 %r
}

define void @late_store(ptr %p, i64 %n) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i2, %body ]
  %go = icmp ult i64 %i, %n
  br i1 %go, label %body, label %out
body:
  %q = getelementptr i8, ptr %p, i64 %i
  %late = icmp eq i64 %i, 99
  %v = zext i1 %late to i8
  store i8 %v, ptr %q
  %i2 = add i64 %i, 1
  br label %loop
out:
  ret void
}

define i32 @one_never_ends(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i2, %loop ]
  %i2 = add i32 %i, 1
  %go = icmp ult i32 %i, %n
  br i1 %go, label %loop, label %out
out:
  ret i32 0
}

define i32 @other_exit(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i2, %loop ]
  %i2 = add i32 %i, 1
  %go = icmp ule i32 %i, %n
  br i1 %go, label %loop, label %out
out:
  ret i32 %i
}

define i32 @ignored_recursion(i32 %n) {
  ret i32 0
}

define i32 @recursion_that_ends(i32 %n) {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %done, label %more
done:
  ret i32 0
more:
  %x = call i32 @recursion_that_ends(i32 %n)
  %z = and i32 %x, 0
  ret i32 %z
}

define i32 @late_recursion(i32 %n) {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %done, label %more
done:
  ret i32 1
more:
  %m = sub i32 %n, 1
  %x = call i32 @late_recursion(i32 %m)
  %y = mul i32 %x, 3
  %late = icmp eq i32 %n, 100
  %one = zext i1 %late to i32
  %z = add i32 %y, %one
  ret i32 %z
}

define i32 @late_overflow(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i2, %body ]
  %go = icmp ult i32 %i, %n
  br i1 %go, label %body, label %out
body:
  %i2 = add nuw i32 %i, 1
  br label %loop
out:
  ret i32 0
}

declare i32 @putchar(i32)

define void @late_output(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i2, %body ]
  %go = icmp ult i32 %i, %n
  br i1 %go, label %body, label %out
body:
  %late = icmp eq i32 %i, 99
  %c = select i1 %late, i32 66, i32 65
  %x = call i32 @putchar(i32 %c)
  %i2 = add i32 %i, 1
  br label %loop
out:
  ret void
}

define void @endless_output() {
entry:
  br label %loop
loop:
  br label %loop
}

declare void @abort() noreturn
define i32 @call_order(i32 %n) {
entry:
  switch i32 %n, label %other [ i32 0, label %stop
    i32 1, label %endless ]
stop:
  call void @abort()
  unreachable
endless:
  %e = call i32 @call_order(i32 1)
  ret i32 %e
other:
  %x = call i32 @call_order(i32 1)
  %y = call i32 @call_order(i32 0)
  ret i32 7
}
