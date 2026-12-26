import FastRange
namespace Micic.Center
theorem ok428254720p0 : check 428254720 528 1056 16384 35678 184 5 2421504 = true := by decide +kernel
theorem ok428254720p1 : check 428254721 528 1056 16384 35677 185 8 2421504 = true := by decide +kernel
theorem win428254720 : region 428254720 433097728 :=
  spanOK (base:=268435456) (k:=428254720) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok428254720p0 ok428254720p1
end Micic.Center
