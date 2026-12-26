import FastRange
namespace Micic.Center
theorem ok930070528p0 : check 930070528 640 1280 24576 52658 187 5 3682304 = true := by decide +kernel
theorem ok930070528p1 : check 930070529 640 1280 24576 52657 188 8 3682304 = true := by decide +kernel
theorem win930070528 : region 930070528 937435136 :=
  spanOK (base:=620756992) (k:=930070528) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok930070528p0 ok930070528p1
end Micic.Center
