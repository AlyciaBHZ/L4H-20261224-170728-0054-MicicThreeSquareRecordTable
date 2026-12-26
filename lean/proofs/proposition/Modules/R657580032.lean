import FastRange
namespace Micic.Center
theorem ok657580032p0 : check 657580032 640 1280 24576 44220 222 5 3682304 = true := by decide +kernel
theorem ok657580032p1 : check 657580033 640 1280 24576 44219 223 8 3682304 = true := by decide +kernel
theorem win657580032 : region 657580032 664944640 :=
  spanOK (base:=620756992) (k:=657580032) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok657580032p0 ok657580032p1
end Micic.Center
