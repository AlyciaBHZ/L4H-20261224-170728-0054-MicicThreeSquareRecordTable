import FastRange
namespace Micic.Center
theorem ok282964480p0 : check 282964480 528 1056 16384 28932 227 5 2421504 = true := by decide +kernel
theorem ok282964480p1 : check 282964481 528 1056 16384 28933 226 8 2421504 = true := by decide +kernel
theorem win282964480 : region 282964480 287807488 :=
  spanOK (base:=268435456) (k:=282964480) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok282964480p0 ok282964480p1
end Micic.Center
