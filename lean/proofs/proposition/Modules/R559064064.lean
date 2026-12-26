import FastRange
namespace Micic.Center
theorem ok559064064p0 : check 559064064 576 1152 18432 40780 213 5 3451136 = true := by decide +kernel
theorem ok559064064p1 : check 559064065 576 1152 18432 40781 213 8 3451136 = true := by decide +kernel
theorem win559064064 : region 559064064 565966336 :=
  spanOK (base:=545259520) (k:=559064064) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok559064064p0 ok559064064p1
end Micic.Center
