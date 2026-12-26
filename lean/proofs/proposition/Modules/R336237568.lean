import FastRange
namespace Micic.Center
theorem ok336237568p0 : check 336237568 528 1056 16384 31574 208 5 2421504 = true := by decide +kernel
theorem ok336237568p1 : check 336237569 528 1056 16384 31573 208 8 2421504 = true := by decide +kernel
theorem win336237568 : region 336237568 341080576 :=
  spanOK (base:=268435456) (k:=336237568) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok336237568p0 ok336237568p1
end Micic.Center
