import FastRange
namespace Micic.Center
theorem ok552161792p0 : check 552161792 576 1152 18432 40526 214 5 3451136 = true := by decide +kernel
theorem ok552161792p1 : check 552161793 576 1152 18432 40527 214 8 3451136 = true := by decide +kernel
theorem win552161792 : region 552161792 559064064 :=
  spanOK (base:=545259520) (k:=552161792) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok552161792p0 ok552161792p1
end Micic.Center
