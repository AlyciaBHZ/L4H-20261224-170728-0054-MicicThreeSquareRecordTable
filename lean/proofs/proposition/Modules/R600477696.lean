import FastRange
namespace Micic.Center
theorem ok600477696p0 : check 600477696 576 1152 18432 42276 206 5 3451136 = true := by decide +kernel
theorem ok600477696p1 : check 600477697 576 1152 18432 42277 205 8 3451136 = true := by decide +kernel
theorem win600477696 : region 600477696 607379968 :=
  spanOK (base:=545259520) (k:=600477696) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok600477696p0 ok600477696p1
end Micic.Center
