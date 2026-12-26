import FastRange
namespace Micic.Center
theorem ok731226112p0 : check 731226112 640 1280 24576 46650 211 5 3682304 = true := by decide +kernel
theorem ok731226112p1 : check 731226113 640 1280 24576 46651 211 8 3682304 = true := by decide +kernel
theorem win731226112 : region 731226112 738590720 :=
  spanOK (base:=620756992) (k:=731226112) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok731226112p0 ok731226112p1
end Micic.Center
