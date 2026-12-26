import FastRange
namespace Micic.Center
theorem ok701767680p0 : check 701767680 640 1280 24576 45694 215 5 3682304 = true := by decide +kernel
theorem ok701767680p1 : check 701767681 640 1280 24576 45693 216 8 3682304 = true := by decide +kernel
theorem win701767680 : region 701767680 709132288 :=
  spanOK (base:=620756992) (k:=701767680) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok701767680p0 ok701767680p1
end Micic.Center
