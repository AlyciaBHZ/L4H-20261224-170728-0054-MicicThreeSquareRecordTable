import FastRange
namespace Micic.Center
theorem ok457312768p0 : check 457312768 528 1056 16384 36880 178 5 2421504 = true := by decide +kernel
theorem ok457312768p1 : check 457312769 528 1056 16384 36879 179 8 2421504 = true := by decide +kernel
theorem win457312768 : region 457312768 462155776 :=
  spanOK (base:=268435456) (k:=457312768) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok457312768p0 ok457312768p1
end Micic.Center
