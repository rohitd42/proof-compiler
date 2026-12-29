; Exceptions, as found by an audit: which are caught, and by whom.
@type_a = external constant ptr
@type_b = external constant ptr
declare i32 @__gxx_personality_v0(...)
declare void @ext()
declare void @thrower() noreturn
declare void @llvm.trap() noreturn

; Throws for zero. Proven first, and then used by those below.
define void @same_helper(i32 %x) noinline {
  %c = icmp eq i32 %x, 0
  br i1 %c, label %t, label %r
t:
  call void @thrower() noreturn
  unreachable
r:
  ret void
}

define i32 @different_clause() personality ptr @__gxx_personality_v0 {
  invoke void @ext() to label %ok unwind label %bad
ok:
  ret i32 0
bad:
  %l = landingpad { ptr, i32 } catch ptr @type_a
  ret i32 1
}

define i32 @different_type() personality ptr @__gxx_personality_v0 {
  invoke void @ext() to label %ok unwind label %bad
ok:
  ret i32 0
bad:
  %l = landingpad { ptr, i32 } catch ptr @type_a
  ret i32 1
}

define i32 @same_clause() personality ptr @__gxx_personality_v0 {
  invoke void @ext() to label %ok unwind label %bad
ok:
  ret i32 0
bad:
  %l = landingpad { ptr, i32 } catch ptr @type_a
  ret i32 1
}

define i32 @different_selector() personality ptr @__gxx_personality_v0 {
  invoke void @ext() to label %ok unwind label %bad
ok:
  ret i32 0
bad:
  %l = landingpad { ptr, i32 } catch ptr @type_a catch ptr null
  %s = extractvalue { ptr, i32 } %l, 1
  ret i32 %s
}

define i32 @different_reused(i32 %x) personality ptr @__gxx_personality_v0 {
  invoke void @same_helper(i32 %x) to label %ok unwind label %bad
ok:
  ret i32 0
bad:
  %l = landingpad { ptr, i32 } catch ptr null
  ret i32 1
}

define i32 @same_reused(i32 %x) personality ptr @__gxx_personality_v0 {
  invoke void @same_helper(i32 %x) to label %ok unwind label %bad
ok:
  ret i32 0
bad:
  %l = landingpad { ptr, i32 } catch ptr null
  ret i32 1
}

define i32 @different_uncaught(i32 %x) {
  call void @thrower() noreturn
  unreachable
}
