import FastRange
namespace Micic.Center
theorem ok307179520p0 : check 307179520 528 1056 16384 30162 217 5 2421504 = true := by decide +kernel
theorem ok307179520p1 : check 307179521 528 1056 16384 30161 218 8 2421504 = true := by decide +kernel
theorem win307179520 : region 307179520 312022528 :=
  spanOK (base:=268435456) (k:=307179520) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok307179520p0 ok307179520p1
end Micic.Center
