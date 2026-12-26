import FastRange
namespace Micic.Center
theorem ok345923584p0 : check 345923584 528 1056 16384 32030 205 5 2421504 = true := by decide +kernel
theorem ok345923584p1 : check 345923585 528 1056 16384 32031 205 8 2421504 = true := by decide +kernel
theorem win345923584 : region 345923584 350766592 :=
  spanOK (base:=268435456) (k:=345923584) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok345923584p0 ok345923584p1
end Micic.Center
