; Exceptions, and integers turned into pointers.
declare i32 @risky(i32)
declare i32 @__gxx_personality_v0(...)

define i32 @same_caught(i32 %x) personality ptr @__gxx_personality_v0 {
  %r = invoke i32 @risky(i32 %x) to label %ok unwind label %bad
ok:
  %s = add i32 %r, 1
  ret i32 %s
bad:
  %e = landingpad { ptr, i32 } catch ptr null
  ret i32 -1
}

define i32 @different_caught(i32 %x) personality ptr @__gxx_personality_v0 {
  %r = invoke i32 @risky(i32 %x) to label %ok unwind label %bad
ok:
  %s = add i32 %r, 1
  ret i32 %s
bad:
  %e = landingpad { ptr, i32 } catch ptr null
  ret i32 -1
}

define i32 @same_passed_on(i32 %x) personality ptr @__gxx_personality_v0 {
  %r = call i32 @risky(i32 %x)
  ret i32 %r
}

define i32 @same_address(ptr %p) {
  %i = ptrtoint ptr %p to i64
  %j = add i64 %i, 4
  %q = inttoptr i64 %j to ptr
  %v = load i32, ptr %q
  ret i32 %v
}
