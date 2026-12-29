target triple = "aarch64-unknown-linux-gnu"
declare double @llvm.fmuladd.f64(double, double, double)
declare double @llvm.minimumnum.f64(double, double)
define double @different_fused(double %a, double %b, double %c) {
  %r = call double @llvm.fmuladd.f64(double %a, double %b, double %c)
  ret double %r
}
define double @different_contracted(double %a, double %b, double %c) {
  %p = fmul contract double %a, %b
  %r = fadd contract double %p, %c
  ret double %r
}
define double @different_zero_select(i1 %c, double %a, double %b) {
  %r = select nsz i1 %c, double %a, double %b
  ret double %r
}
define double @different_zero_min(double %a, double %b) {
  %r = call nsz double @llvm.minimumnum.f64(double %a, double %b)
  ret double %r
}
define double @same_zero_min(double %a, double %b) {
  %r = call nsz double @llvm.minimumnum.f64(double %a, double %b)
  ret double %r
}
