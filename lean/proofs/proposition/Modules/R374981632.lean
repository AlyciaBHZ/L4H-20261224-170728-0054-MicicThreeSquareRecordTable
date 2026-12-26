import FastRange
namespace Micic.Center
theorem ok374981632p0 : check 374981632 528 1056 16384 33364 197 5 2421504 = true := by decide +kernel
theorem ok374981632p1 : check 374981633 528 1056 16384 33363 197 8 2421504 = true := by decide +kernel
theorem win374981632 : region 374981632 379824640 :=
  spanOK (base:=268435456) (k:=374981632) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok374981632p0 ok374981632p1
end Micic.Center
