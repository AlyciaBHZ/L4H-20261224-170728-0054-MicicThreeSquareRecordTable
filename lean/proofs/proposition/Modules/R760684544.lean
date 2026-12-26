import FastRange
namespace Micic.Center
theorem ok760684544p0 : check 760684544 640 1280 24576 47588 207 5 3682304 = true := by decide +kernel
theorem ok760684544p1 : check 760684545 640 1280 24576 47589 207 8 3682304 = true := by decide +kernel
theorem win760684544 : region 760684544 768049152 :=
  spanOK (base:=620756992) (k:=760684544) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok760684544p0 ok760684544p1
end Micic.Center
