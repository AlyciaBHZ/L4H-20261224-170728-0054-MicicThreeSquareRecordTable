import FastRange
namespace Micic.Center
theorem ok797507584p0 : check 797507584 640 1280 24576 48736 202 5 3682304 = true := by decide +kernel
theorem ok797507584p1 : check 797507585 640 1280 24576 48735 202 8 3682304 = true := by decide +kernel
theorem win797507584 : region 797507584 804872192 :=
  spanOK (base:=620756992) (k:=797507584) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok797507584p0 ok797507584p1
end Micic.Center
