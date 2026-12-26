import FastRange
namespace Micic.Center
theorem ok452469760p0 : check 452469760 528 1056 16384 36682 179 5 2421504 = true := by decide +kernel
theorem ok452469760p1 : check 452469761 528 1056 16384 36681 180 8 2421504 = true := by decide +kernel
theorem win452469760 : region 452469760 457312768 :=
  spanOK (base:=268435456) (k:=452469760) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok452469760p0 ok452469760p1
end Micic.Center
