import FastRange
namespace Micic.Center
theorem ok841695232p0 : check 841695232 640 1280 24576 50076 197 5 3682304 = true := by decide +kernel
theorem ok841695232p1 : check 841695233 640 1280 24576 50077 197 8 3682304 = true := by decide +kernel
theorem win841695232 : region 841695232 849059840 :=
  spanOK (base:=620756992) (k:=841695232) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok841695232p0 ok841695232p1
end Micic.Center
