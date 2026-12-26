import FastRange
namespace Micic.Center
theorem ok297493504p0 : check 297493504 528 1056 16384 29676 221 5 2421504 = true := by decide +kernel
theorem ok297493504p1 : check 297493505 528 1056 16384 29675 221 8 2421504 = true := by decide +kernel
theorem win297493504 : region 297493504 302336512 :=
  spanOK (base:=268435456) (k:=297493504) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok297493504p0 ok297493504p1
end Micic.Center
