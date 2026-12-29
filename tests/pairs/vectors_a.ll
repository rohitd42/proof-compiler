define <4 x i32> @different_sum(<4 x i32> %a, <4 x i32> %b) {
  %r = add <4 x i32> %a, %b
  ret <4 x i32> %r
}
define i32 @same_total(<4 x i32> %a) {
  %r = call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %a)
  ret i32 %r
}
define i32 @same_clamped(ptr %p) {
  %v = load <4 x i32>, ptr %p, align 4
  %c = icmp sgt <4 x i32> %v, zeroinitializer
  %s = select <4 x i1> %c, <4 x i32> %v, <4 x i32> zeroinitializer
  %h = shufflevector <4 x i32> %s, <4 x i32> poison, <4 x i32> <i32 2, i32 3, i32 poison, i32 poison>
  %t = add <4 x i32> %s, %h
  %a = extractelement <4 x i32> %t, i64 0
  %b = extractelement <4 x i32> %t, i64 1
  %r = add i32 %a, %b
  ret i32 %r
}
define i16 @same_mask(ptr %p) {
  %v = load <16 x i8>, ptr %p, align 1
  %c = icmp eq <16 x i8> %v, splat (i8 7)
  %m = bitcast <16 x i1> %c to i16
  ret i16 %m
}
define <2 x float> @same_scale(<2 x float> %v, float %k) {
  %i = insertelement <2 x float> poison, float %k, i32 0
  %s = shufflevector <2 x float> %i, <2 x float> poison, <2 x i32> zeroinitializer
  %r = fmul <2 x float> %v, %s
  ret <2 x float> %r
}
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>)
