import FastRange
namespace Micic.Center
theorem ok878518272p0 : check 878518272 640 1280 24576 51168 193 5 3682304 = true := by decide +kernel
theorem ok878518272p1 : check 878518273 640 1280 24576 51167 193 8 3682304 = true := by decide +kernel
theorem win878518272 : region 878518272 885882880 :=
  spanOK (base:=620756992) (k:=878518272) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok878518272p0 ok878518272p1
end Micic.Center
