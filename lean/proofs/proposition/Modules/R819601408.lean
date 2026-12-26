import FastRange
namespace Micic.Center
theorem ok819601408p0 : check 819601408 640 1280 24576 49410 200 5 3682304 = true := by decide +kernel
theorem ok819601408p1 : check 819601409 640 1280 24576 49411 199 8 3682304 = true := by decide +kernel
theorem win819601408 : region 819601408 826966016 :=
  spanOK (base:=620756992) (k:=819601408) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok819601408p0 ok819601408p1
end Micic.Center
