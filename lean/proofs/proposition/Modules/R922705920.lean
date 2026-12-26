import FastRange
namespace Micic.Center
theorem ok922705920p0 : check 922705920 640 1280 24576 52448 188 5 3682304 = true := by decide +kernel
theorem ok922705920p1 : check 922705921 640 1280 24576 52447 188 8 3682304 = true := by decide +kernel
theorem win922705920 : region 922705920 930070528 :=
  spanOK (base:=620756992) (k:=922705920) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok922705920p0 ok922705920p1
end Micic.Center
