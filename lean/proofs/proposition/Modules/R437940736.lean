import FastRange
namespace Micic.Center
theorem ok437940736p0 : check 437940736 528 1056 16384 36082 183 5 2421504 = true := by decide +kernel
theorem ok437940736p1 : check 437940737 528 1056 16384 36083 182 8 2421504 = true := by decide +kernel
theorem win437940736 : region 437940736 442783744 :=
  spanOK (base:=268435456) (k:=437940736) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok437940736p0 ok437940736p1
end Micic.Center
