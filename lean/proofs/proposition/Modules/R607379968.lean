import FastRange
namespace Micic.Center
theorem ok607379968p0 : check 607379968 576 1152 18432 42520 205 5 3451136 = true := by decide +kernel
theorem ok607379968p1 : check 607379969 576 1152 18432 42521 204 8 3451136 = true := by decide +kernel
theorem win607379968 : region 607379968 614282240 :=
  spanOK (base:=545259520) (k:=607379968) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok607379968p0 ok607379968p1
end Micic.Center
