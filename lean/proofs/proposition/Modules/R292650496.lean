import FastRange
namespace Micic.Center
theorem ok292650496p0 : check 292650496 528 1056 16384 29430 223 5 2421504 = true := by decide +kernel
theorem ok292650496p1 : check 292650497 528 1056 16384 29429 223 8 2421504 = true := by decide +kernel
theorem win292650496 : region 292650496 297493504 :=
  spanOK (base:=268435456) (k:=292650496) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok292650496p0 ok292650496p1
end Micic.Center
