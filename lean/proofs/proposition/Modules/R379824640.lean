import FastRange
namespace Micic.Center
theorem ok379824640p0 : check 379824640 528 1056 16384 33580 196 5 2421504 = true := by decide +kernel
theorem ok379824640p1 : check 379824641 528 1056 16384 33581 195 8 2421504 = true := by decide +kernel
theorem win379824640 : region 379824640 384667648 :=
  spanOK (base:=268435456) (k:=379824640) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok379824640p0 ok379824640p1
end Micic.Center
