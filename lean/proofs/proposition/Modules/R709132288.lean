import FastRange
namespace Micic.Center
theorem ok709132288p0 : check 709132288 640 1280 24576 45934 215 5 3682304 = true := by decide +kernel
theorem ok709132288p1 : check 709132289 640 1280 24576 45935 214 8 3682304 = true := by decide +kernel
theorem win709132288 : region 709132288 716496896 :=
  spanOK (base:=620756992) (k:=709132288) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok709132288p0 ok709132288p1
end Micic.Center
