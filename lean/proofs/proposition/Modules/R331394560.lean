import FastRange
namespace Micic.Center
theorem ok331394560p0 : check 331394560 528 1056 16384 31342 210 5 2421504 = true := by decide +kernel
theorem ok331394560p1 : check 331394561 528 1056 16384 31343 209 8 2421504 = true := by decide +kernel
theorem win331394560 : region 331394560 336237568 :=
  spanOK (base:=268435456) (k:=331394560) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok331394560p0 ok331394560p1
end Micic.Center
