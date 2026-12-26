import FastRange
namespace Micic.Center
theorem ok442783744p0 : check 442783744 528 1056 16384 36284 181 5 2421504 = true := by decide +kernel
theorem ok442783744p1 : check 442783745 528 1056 16384 36283 182 8 2421504 = true := by decide +kernel
theorem win442783744 : region 442783744 447626752 :=
  spanOK (base:=268435456) (k:=442783744) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok442783744p0 ok442783744p1
end Micic.Center
