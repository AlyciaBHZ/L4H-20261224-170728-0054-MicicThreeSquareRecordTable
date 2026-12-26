import FastRange
namespace Micic.Center
theorem ok462155776p0 : check 462155776 528 1056 16384 37076 170 5 2230272 = true := by decide +kernel
theorem ok462155776p1 : check 462155777 528 1056 16384 37075 170 8 2230272 = true := by decide +kernel
theorem win462155776 : region 462155776 466616320 :=
  spanOK (base:=268435456) (k:=462155776) (len:=2230272)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok462155776p0 ok462155776p1
end Micic.Center
