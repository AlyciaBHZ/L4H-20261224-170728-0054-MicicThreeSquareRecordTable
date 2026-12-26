import FastRange
namespace Micic.Center
theorem ok768049152p0 : check 768049152 640 1280 24576 47820 206 5 3682304 = true := by decide +kernel
theorem ok768049152p1 : check 768049153 640 1280 24576 47819 207 8 3682304 = true := by decide +kernel
theorem win768049152 : region 768049152 775413760 :=
  spanOK (base:=620756992) (k:=768049152) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok768049152p0 ok768049152p1
end Micic.Center
