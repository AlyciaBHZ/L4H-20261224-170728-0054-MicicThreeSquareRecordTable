import FastRange
namespace Micic.Center
theorem ok370138624p0 : check 370138624 528 1056 16384 33144 199 5 2421504 = true := by decide +kernel
theorem ok370138624p1 : check 370138625 528 1056 16384 33145 198 8 2421504 = true := by decide +kernel
theorem win370138624 : region 370138624 374981632 :=
  spanOK (base:=268435456) (k:=370138624) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok370138624p0 ok370138624p1
end Micic.Center
