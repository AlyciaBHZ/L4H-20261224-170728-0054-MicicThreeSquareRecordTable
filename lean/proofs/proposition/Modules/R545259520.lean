import FastRange
namespace Micic.Center
theorem ok545259520p0 : check 545259520 576 1152 18432 40270 215 5 3451136 = true := by decide +kernel
theorem ok545259520p1 : check 545259521 576 1152 18432 40271 215 8 3451136 = true := by decide +kernel
theorem win545259520 : region 545259520 552161792 :=
  spanOK (base:=545259520) (k:=545259520) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok545259520p0 ok545259520p1
end Micic.Center
