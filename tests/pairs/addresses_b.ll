define i1 @different_merged() {
  %c = or i1 false, false
  ret i1 %c
}
define i1 @same_not_merged() {
  %c = or i1 false, false
  ret i1 %c
}
define i1 @same_other_contents() {
  %c = or i1 false, false
  ret i1 %c
}
define i1 @different_returned() {
  ret i1 false
}
define i1 @different_lifetimes() {
  %x = alloca i32
  store volatile i32 1, ptr %x
  store volatile i32 1, ptr %x
  ret i1 false
}
define i1 @different_functions() {
  ret i1 false
}
define i1 @same_functions() {
  ret i1 false
}
