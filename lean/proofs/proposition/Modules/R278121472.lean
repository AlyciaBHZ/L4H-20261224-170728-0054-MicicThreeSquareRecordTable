import FastRange
namespace Micic.Center
theorem ok278121472p0 : check 278121472 528 1056 16384 28680 228 5 2421504 = true := by decide +kernel
theorem ok278121472p1 : check 278121473 528 1056 16384 28679 229 8 2421504 = true := by decide +kernel
theorem win278121472 : region 278121472 282964480 :=
  spanOK (base:=268435456) (k:=278121472) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok278121472p0 ok278121472p1
end Micic.Center
