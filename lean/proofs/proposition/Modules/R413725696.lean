import FastRange
namespace Micic.Center
theorem ok413725696p0 : check 413725696 528 1056 16384 35062 187 5 2421504 = true := by decide +kernel
theorem ok413725696p1 : check 413725697 528 1056 16384 35061 188 8 2421504 = true := by decide +kernel
theorem win413725696 : region 413725696 418568704 :=
  spanOK (base:=268435456) (k:=413725696) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok413725696p0 ok413725696p1
end Micic.Center
