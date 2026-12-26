import FastRange
namespace Micic.Center
theorem ok404039680p0 : check 404039680 528 1056 16384 34644 190 5 2421504 = true := by decide +kernel
theorem ok404039680p1 : check 404039681 528 1056 16384 34645 190 8 2421504 = true := by decide +kernel
theorem win404039680 : region 404039680 408882688 :=
  spanOK (base:=268435456) (k:=404039680) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok404039680p0 ok404039680p1
end Micic.Center
