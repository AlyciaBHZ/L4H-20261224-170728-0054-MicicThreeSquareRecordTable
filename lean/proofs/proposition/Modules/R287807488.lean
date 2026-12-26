import FastRange
namespace Micic.Center
theorem ok287807488p0 : check 287807488 528 1056 16384 29182 225 5 2421504 = true := by decide +kernel
theorem ok287807488p1 : check 287807489 528 1056 16384 29183 224 8 2421504 = true := by decide +kernel
theorem win287807488 : region 287807488 292650496 :=
  spanOK (base:=268435456) (k:=287807488) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok287807488p0 ok287807488p1
end Micic.Center
