import FastRange
namespace Micic.Center
theorem ok355609600p0 : check 355609600 528 1056 16384 32480 203 5 2421504 = true := by decide +kernel
theorem ok355609600p1 : check 355609601 528 1056 16384 32481 202 8 2421504 = true := by decide +kernel
theorem win355609600 : region 355609600 360452608 :=
  spanOK (base:=268435456) (k:=355609600) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok355609600p0 ok355609600p1
end Micic.Center
