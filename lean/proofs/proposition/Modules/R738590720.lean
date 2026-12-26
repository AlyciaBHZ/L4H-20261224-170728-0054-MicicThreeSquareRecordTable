import FastRange
namespace Micic.Center
theorem ok738590720p0 : check 738590720 640 1280 24576 46886 211 5 3682304 = true := by decide +kernel
theorem ok738590720p1 : check 738590721 640 1280 24576 46887 210 8 3682304 = true := by decide +kernel
theorem win738590720 : region 738590720 745955328 :=
  spanOK (base:=620756992) (k:=738590720) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok738590720p0 ok738590720p1
end Micic.Center
