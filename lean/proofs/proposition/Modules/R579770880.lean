import FastRange
namespace Micic.Center
theorem ok579770880p0 : check 579770880 576 1152 18432 41536 209 5 3451136 = true := by decide +kernel
theorem ok579770880p1 : check 579770881 576 1152 18432 41535 209 8 3451136 = true := by decide +kernel
theorem win579770880 : region 579770880 586673152 :=
  spanOK (base:=545259520) (k:=579770880) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok579770880p0 ok579770880p1
end Micic.Center
