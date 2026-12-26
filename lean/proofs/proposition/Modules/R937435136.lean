import FastRange
namespace Micic.Center
theorem ok937435136p0 : check 937435136 640 1280 24576 52866 187 5 3682304 = true := by decide +kernel
theorem ok937435136p1 : check 937435137 640 1280 24576 52867 187 8 3682304 = true := by decide +kernel
theorem win937435136 : region 937435136 944799744 :=
  spanOK (base:=620756992) (k:=937435136) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok937435136p0 ok937435136p1
end Micic.Center
