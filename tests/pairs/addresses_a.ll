; When two things may have the same address: equal constants or functions that a
; linker may merge, and stack slots that are not needed at the same time.
@s1 = private unnamed_addr constant [4 x i8] c"abc\00"
@s2 = private unnamed_addr constant [4 x i8] c"abc\00"
@s3 = private unnamed_addr constant [4 x i8] c"abd\00"
@n1 = constant i32 5
@n2 = constant i32 5
define i1 @different_merged() {
  %c = icmp eq ptr @s1, @s2
  ret i1 %c
}
define i1 @same_not_merged() {
  %c = icmp eq ptr @n1, @n2
  ret i1 %c
}
define i1 @same_other_contents() {
  %c = icmp eq ptr @s1, @s3
  ret i1 %c
}
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
define i64 @spot() {
  %x = alloca i32
  %a = ptrtoint ptr %x to i64
  ret i64 %a
}
define i1 @different_returned() noinline {
  %a = call i64 @spot()
  %b = call i64 @spot()
  %c = icmp eq i64 %a, %b
  ret i1 %c
}
define i1 @different_lifetimes() {
  %x = alloca i32
  %y = alloca i32
  call void @llvm.lifetime.start.p0(ptr %x)
  store volatile i32 1, ptr %x
  %a = ptrtoint ptr %x to i64
  call void @llvm.lifetime.end.p0(ptr %x)
  call void @llvm.lifetime.start.p0(ptr %y)
  store volatile i32 1, ptr %y
  %b = ptrtoint ptr %y to i64
  call void @llvm.lifetime.end.p0(ptr %y)
  %c = icmp eq i64 %a, %b
  ret i1 %c
}
define internal void @f1() unnamed_addr {
  ret void
}
define internal void @f2() unnamed_addr {
  ret void
}
define internal void @h1() {
  ret void
}
define internal void @h2() {
  ret void
}
define i1 @different_functions() {
  %c = icmp eq ptr @f1, @f2
  ret i1 %c
}
define i1 @same_functions() {
  %c = icmp eq ptr @h1, @h2
  ret i1 %c
}
