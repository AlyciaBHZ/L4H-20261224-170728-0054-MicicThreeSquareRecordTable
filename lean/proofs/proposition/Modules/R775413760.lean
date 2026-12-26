import FastRange
namespace Micic.Center
theorem ok775413760p0 : check 775413760 640 1280 24576 48050 205 5 3682304 = true := by decide +kernel
theorem ok775413760p1 : check 775413761 640 1280 24576 48051 205 8 3682304 = true := by decide +kernel
theorem win775413760 : region 775413760 782778368 :=
  spanOK (base:=620756992) (k:=775413760) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok775413760p0 ok775413760p1
end Micic.Center
