define <4 x i32> @different_sum(<4 x i32> %a, <4 x i32> %b) {
  %r = sub <4 x i32> %a, %b
  ret <4 x i32> %r
}
define i32 @same_total(<4 x i32> %a) {
  %x = extractelement <4 x i32> %a, i32 0
  %y = extractelement <4 x i32> %a, i32 1
  %z = extractelement <4 x i32> %a, i32 2
  %w = extractelement <4 x i32> %a, i32 3
  %p = add i32 %w, %z
  %q = add i32 %p, %y
  %r = add i32 %q, %x
  ret i32 %r
}
define i32 @same_clamped(ptr %p) {
  br label %l
l:
  %i = phi i64 [0, %0], [%j, %l]
  %s = phi i32 [0, %0], [%t, %l]
  %q = getelementptr i32, ptr %p, i64 %i
  %v = load i32, ptr %q, align 4
  %m = call i32 @llvm.smax.i32(i32 %v, i32 0)
  %t = add i32 %s, %m
  %j = add i64 %i, 1
  %c = icmp eq i64 %j, 4
  br i1 %c, label %x, label %l
x:
  ret i32 %t
}
define i16 @same_mask(ptr %p) {
  br label %l
l:
  %i = phi i16 [0, %0], [%j, %l]
  %s = phi i16 [0, %0], [%t, %l]
  %q = getelementptr i8, ptr %p, i16 %i
  %v = load i8, ptr %q
  %e = icmp eq i8 %v, 7
  %b = zext i1 %e to i16
  %sh = shl i16 %b, %i
  %t = or i16 %s, %sh
  %j = add i16 %i, 1
  %c = icmp eq i16 %j, 16
  br i1 %c, label %x, label %l
x:
  ret i16 %t
}
define <2 x float> @same_scale(<2 x float> %v, float %k) {
  %a = extractelement <2 x float> %v, i64 0
  %b = extractelement <2 x float> %v, i64 1
  %x = fmul float %a, %k
  %y = fmul float %b, %k
  %r = insertelement <2 x float> poison, float %y, i64 1
  %s = insertelement <2 x float> %r, float %x, i64 0
  ret <2 x float> %s
}
declare i32 @llvm.smax.i32(i32, i32)
