import FastRange
namespace Micic.Center
theorem ok341080576p0 : check 341080576 528 1056 16384 31802 207 5 2421504 = true := by decide +kernel
theorem ok341080576p1 : check 341080577 528 1056 16384 31803 206 8 2421504 = true := by decide +kernel
theorem win341080576 : region 341080576 345923584 :=
  spanOK (base:=268435456) (k:=341080576) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok341080576p0 ok341080576p1
end Micic.Center
