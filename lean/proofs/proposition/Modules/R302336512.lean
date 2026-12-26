import FastRange
namespace Micic.Center
theorem ok302336512p0 : check 302336512 528 1056 16384 29920 219 5 2421504 = true := by decide +kernel
theorem ok302336512p1 : check 302336513 528 1056 16384 29919 219 8 2421504 = true := by decide +kernel
theorem win302336512 : region 302336512 307179520 :=
  spanOK (base:=268435456) (k:=302336512) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok302336512p0 ok302336512p1
end Micic.Center
