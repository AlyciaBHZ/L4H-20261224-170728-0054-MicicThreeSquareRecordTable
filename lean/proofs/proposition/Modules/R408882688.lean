import FastRange
namespace Micic.Center
theorem ok408882688p0 : check 408882688 528 1056 16384 34854 189 5 2421504 = true := by decide +kernel
theorem ok408882688p1 : check 408882689 528 1056 16384 34853 189 8 2421504 = true := by decide +kernel
theorem win408882688 : region 408882688 413725696 :=
  spanOK (base:=268435456) (k:=408882688) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok408882688p0 ok408882688p1
end Micic.Center
