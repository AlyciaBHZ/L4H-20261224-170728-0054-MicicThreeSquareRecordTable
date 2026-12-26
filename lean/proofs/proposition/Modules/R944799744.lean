import FastRange
namespace Micic.Center
theorem ok944799744p0 : check 944799744 640 1280 24576 53076 186 5 3682304 = true := by decide +kernel
theorem ok944799744p1 : check 944799745 640 1280 24576 53075 186 8 3682304 = true := by decide +kernel
theorem win944799744 : region 944799744 952164352 :=
  spanOK (base:=620756992) (k:=944799744) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok944799744p0 ok944799744p1
end Micic.Center
