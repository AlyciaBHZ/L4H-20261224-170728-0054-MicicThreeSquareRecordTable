import FastRange
namespace Micic.Center
theorem ok885882880p0 : check 885882880 640 1280 24576 51384 192 5 3682304 = true := by decide +kernel
theorem ok885882880p1 : check 885882881 640 1280 24576 51383 192 8 3682304 = true := by decide +kernel
theorem win885882880 : region 885882880 893247488 :=
  spanOK (base:=620756992) (k:=885882880) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok885882880p0 ok885882880p1
end Micic.Center
