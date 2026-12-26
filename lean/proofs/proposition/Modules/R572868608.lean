import FastRange
namespace Micic.Center
theorem ok572868608p0 : check 572868608 576 1152 18432 41286 210 5 3451136 = true := by decide +kernel
theorem ok572868608p1 : check 572868609 576 1152 18432 41285 211 8 3451136 = true := by decide +kernel
theorem win572868608 : region 572868608 579770880 :=
  spanOK (base:=545259520) (k:=572868608) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok572868608p0 ok572868608p1
end Micic.Center
