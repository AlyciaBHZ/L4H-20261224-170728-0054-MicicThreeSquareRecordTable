import FastRange
namespace Micic.Center
theorem ok614282240p0 : check 614282240 576 1152 18432 42764 196 5 3237376 = true := by decide +kernel
theorem ok614282240p1 : check 614282241 576 1152 18432 42763 196 8 3237376 = true := by decide +kernel
theorem win614282240 : region 614282240 620756992 :=
  spanOK (base:=545259520) (k:=614282240) (len:=3237376)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok614282240p0 ok614282240p1
end Micic.Center
