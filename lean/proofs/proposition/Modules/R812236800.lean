import FastRange
namespace Micic.Center
theorem ok812236800p0 : check 812236800 640 1280 24576 49186 201 5 3682304 = true := by decide +kernel
theorem ok812236800p1 : check 812236801 640 1280 24576 49187 200 8 3682304 = true := by decide +kernel
theorem win812236800 : region 812236800 819601408 :=
  spanOK (base:=620756992) (k:=812236800) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok812236800p0 ok812236800p1
end Micic.Center
