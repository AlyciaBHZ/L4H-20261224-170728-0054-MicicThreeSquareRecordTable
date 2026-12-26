import FastRange
namespace Micic.Center
theorem ok782778368p0 : check 782778368 640 1280 24576 48280 204 5 3682304 = true := by decide +kernel
theorem ok782778368p1 : check 782778369 640 1280 24576 48279 205 8 3682304 = true := by decide +kernel
theorem win782778368 : region 782778368 790142976 :=
  spanOK (base:=620756992) (k:=782778368) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok782778368p0 ok782778368p1
end Micic.Center
