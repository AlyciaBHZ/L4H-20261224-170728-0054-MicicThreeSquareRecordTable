import FastRange
namespace Micic.Center
theorem ok321708544p0 : check 321708544 528 1056 16384 30876 212 5 2421504 = true := by decide +kernel
theorem ok321708544p1 : check 321708545 528 1056 16384 30875 213 8 2421504 = true := by decide +kernel
theorem win321708544 : region 321708544 326551552 :=
  spanOK (base:=268435456) (k:=321708544) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok321708544p0 ok321708544p1
end Micic.Center
