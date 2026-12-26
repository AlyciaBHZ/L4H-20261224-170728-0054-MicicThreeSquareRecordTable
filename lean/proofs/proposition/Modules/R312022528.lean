import FastRange
namespace Micic.Center
theorem ok312022528p0 : check 312022528 528 1056 16384 30402 215 5 2421504 = true := by decide +kernel
theorem ok312022528p1 : check 312022529 528 1056 16384 30401 216 8 2421504 = true := by decide +kernel
theorem win312022528 : region 312022528 316865536 :=
  spanOK (base:=268435456) (k:=312022528) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok312022528p0 ok312022528p1
end Micic.Center
