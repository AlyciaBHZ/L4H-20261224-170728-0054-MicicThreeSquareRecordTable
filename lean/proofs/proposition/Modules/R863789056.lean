import FastRange
namespace Micic.Center
theorem ok863789056p0 : check 863789056 640 1280 24576 50734 195 5 3682304 = true := by decide +kernel
theorem ok863789056p1 : check 863789057 640 1280 24576 50735 194 8 3682304 = true := by decide +kernel
theorem win863789056 : region 863789056 871153664 :=
  spanOK (base:=620756992) (k:=863789056) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok863789056p0 ok863789056p1
end Micic.Center
