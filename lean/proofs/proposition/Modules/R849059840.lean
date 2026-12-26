import FastRange
namespace Micic.Center
theorem ok849059840p0 : check 849059840 640 1280 24576 50296 197 5 3682304 = true := by decide +kernel
theorem ok849059840p1 : check 849059841 640 1280 24576 50297 196 8 3682304 = true := by decide +kernel
theorem win849059840 : region 849059840 856424448 :=
  spanOK (base:=620756992) (k:=849059840) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok849059840p0 ok849059840p1
end Micic.Center
