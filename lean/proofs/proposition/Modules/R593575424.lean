import FastRange
namespace Micic.Center
theorem ok593575424p0 : check 593575424 576 1152 18432 42032 206 5 3451136 = true := by decide +kernel
theorem ok593575424p1 : check 593575425 576 1152 18432 42031 207 8 3451136 = true := by decide +kernel
theorem win593575424 : region 593575424 600477696 :=
  spanOK (base:=545259520) (k:=593575424) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok593575424p0 ok593575424p1
end Micic.Center
