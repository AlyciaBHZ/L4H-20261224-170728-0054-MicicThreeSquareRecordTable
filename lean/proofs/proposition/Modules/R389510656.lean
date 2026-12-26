import FastRange
namespace Micic.Center
theorem ok389510656p0 : check 389510656 528 1056 16384 34010 193 5 2421504 = true := by decide +kernel
theorem ok389510656p1 : check 389510657 528 1056 16384 34011 193 8 2421504 = true := by decide +kernel
theorem win389510656 : region 389510656 394353664 :=
  spanOK (base:=268435456) (k:=389510656) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok389510656p0 ok389510656p1
end Micic.Center
