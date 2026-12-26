import FastRange
namespace Micic.Center
theorem ok753319936p0 : check 753319936 640 1280 24576 47356 208 5 3682304 = true := by decide +kernel
theorem ok753319936p1 : check 753319937 640 1280 24576 47355 208 8 3682304 = true := by decide +kernel
theorem win753319936 : region 753319936 760684544 :=
  spanOK (base:=620756992) (k:=753319936) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok753319936p0 ok753319936p1
end Micic.Center
