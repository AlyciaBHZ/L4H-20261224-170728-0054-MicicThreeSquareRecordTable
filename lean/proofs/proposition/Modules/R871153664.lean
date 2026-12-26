import FastRange
namespace Micic.Center
theorem ok871153664p0 : check 871153664 640 1280 24576 50952 193 5 3682304 = true := by decide +kernel
theorem ok871153664p1 : check 871153665 640 1280 24576 50951 194 8 3682304 = true := by decide +kernel
theorem win871153664 : region 871153664 878518272 :=
  spanOK (base:=620756992) (k:=871153664) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok871153664p0 ok871153664p1
end Micic.Center
