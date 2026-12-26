import FastRange
namespace Micic.Center
theorem ok586673152p0 : check 586673152 576 1152 18432 41784 208 5 3451136 = true := by decide +kernel
theorem ok586673152p1 : check 586673153 576 1152 18432 41785 207 8 3451136 = true := by decide +kernel
theorem win586673152 : region 586673152 593575424 :=
  spanOK (base:=545259520) (k:=586673152) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok586673152p0 ok586673152p1
end Micic.Center
