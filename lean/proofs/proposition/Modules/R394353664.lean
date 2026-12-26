import FastRange
namespace Micic.Center
theorem ok394353664p0 : check 394353664 528 1056 16384 34222 193 5 2421504 = true := by decide +kernel
theorem ok394353664p1 : check 394353665 528 1056 16384 34223 192 8 2421504 = true := by decide +kernel
theorem win394353664 : region 394353664 399196672 :=
  spanOK (base:=268435456) (k:=394353664) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok394353664p0 ok394353664p1
end Micic.Center
