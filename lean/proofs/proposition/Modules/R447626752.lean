import FastRange
namespace Micic.Center
theorem ok447626752p0 : check 447626752 528 1056 16384 36484 180 5 2421504 = true := by decide +kernel
theorem ok447626752p1 : check 447626753 528 1056 16384 36483 181 8 2421504 = true := by decide +kernel
theorem win447626752 : region 447626752 452469760 :=
  spanOK (base:=268435456) (k:=447626752) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok447626752p0 ok447626752p1
end Micic.Center
