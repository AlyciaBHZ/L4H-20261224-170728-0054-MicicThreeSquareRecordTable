import FastRange
namespace Micic.Center
theorem ok316865536p0 : check 316865536 528 1056 16384 30640 214 5 2421504 = true := by decide +kernel
theorem ok316865536p1 : check 316865537 528 1056 16384 30639 214 8 2421504 = true := by decide +kernel
theorem win316865536 : region 316865536 321708544 :=
  spanOK (base:=268435456) (k:=316865536) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok316865536p0 ok316865536p1
end Micic.Center
