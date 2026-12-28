; Pairs that look equal to careless induction. None may be reported as proven.

; Same for the first 99 iterations.
define i32 @late_value(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i2, %body ]
  %r = phi i32 [ 0, %entry ], [ %r2, %body ]
  %go = icmp ult i32 %i, %n
  br i1 %go, label %body, label %out
body:
  %m = mul i32 %r, 3
  %r2 = xor i32 %m, %i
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
  store i8 0, ptr %q
  %i2 = add i64 %i, 1
  br label %loop
out:
  ret void
}

; Never ends for n = 1000; the other side does.
define i32 @one_never_ends(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i2, %loop ]
  %stuck = icmp eq i32 %i, 1000
  %step = select i1 %stuck, i32 0, i32 1
  %i2 = add i32 %i, %step
  %go = icmp ult i32 %i, %n
  br i1 %go, label %loop, label %out
out:
  ret i32 0
}

; Ends after n trips against ending after n + 1, with nothing else to see.
define i32 @other_exit(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i2, %loop ]
  %i2 = add i32 %i, 1
  %go = icmp ult i32 %i, %n
  br i1 %go, label %loop, label %out
out:
  ret i32 %i
}

; The result of the endless recursion is thrown away.
define i32 @ignored_recursion(i32 %n) {
  %m = add i32 %n, 1
  %x = call i32 @ignored_recursion(i32 %m)
  %z = mul i32 %x, 0
  ret i32 %z
}

; Recursion that ends against recursion that does not.
define i32 @recursion_that_ends(i32 %n) {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %done, label %more
done:
  ret i32 0
more:
  %m = sub i32 %n, 1
  %x = call i32 @recursion_that_ends(i32 %m)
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
  %z = mul i32 %x, 3
  ret i32 %z
}

; Undefined only once the counter has wrapped, which the other side allows.
define i32 @late_overflow(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i2, %body ]
  %go = icmp ult i32 %i, %n
  br i1 %go, label %body, label %out
body:
  %i2 = add nuw i32 %i, 1
  %s = add nsw i32 %i, 1
  %bad = icmp eq i32 %s, -2147483647
  %d = select i1 %bad, i32 0, i32 1
  %u = udiv i32 1, %d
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
  %x = call i32 @putchar(i32 65)
  %i2 = add i32 %i, 1
  br label %loop
out:
  ret void
}

; Prints forever, against going round in silence.
define void @endless_output() {
entry:
  br label %loop
loop:
  %x = call i32 @putchar(i32 65)
  br label %loop
}

; One call panics and the other never ends, so their order matters.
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
  %x = call i32 @call_order(i32 0)
  %y = call i32 @call_order(i32 1)
  ret i32 7
}
