import FastRange
namespace Micic.Center
theorem ok694403072p0 : check 694403072 640 1280 24576 45452 216 5 3682304 = true := by decide +kernel
theorem ok694403072p1 : check 694403073 640 1280 24576 45451 217 8 3682304 = true := by decide +kernel
theorem win694403072 : region 694403072 701767680 :=
  spanOK (base:=620756992) (k:=694403072) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok694403072p0 ok694403072p1
end Micic.Center
