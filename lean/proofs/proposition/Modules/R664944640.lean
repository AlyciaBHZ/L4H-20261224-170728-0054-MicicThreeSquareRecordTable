import FastRange
namespace Micic.Center
theorem ok664944640p0 : check 664944640 640 1280 24576 44468 222 5 3682304 = true := by decide +kernel
theorem ok664944640p1 : check 664944641 640 1280 24576 44469 221 8 3682304 = true := by decide +kernel
theorem win664944640 : region 664944640 672309248 :=
  spanOK (base:=620756992) (k:=664944640) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok664944640p0 ok664944640p1
end Micic.Center
