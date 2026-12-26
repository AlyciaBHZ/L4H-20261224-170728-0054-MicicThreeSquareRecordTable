import FastRange
namespace Micic.Center
theorem ok635486208p0 : check 635486208 640 1280 24576 43464 226 5 3682304 = true := by decide +kernel
theorem ok635486208p1 : check 635486209 640 1280 24576 43463 227 8 3682304 = true := by decide +kernel
theorem win635486208 : region 635486208 642850816 :=
  spanOK (base:=620756992) (k:=635486208) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok635486208p0 ok635486208p1
end Micic.Center
