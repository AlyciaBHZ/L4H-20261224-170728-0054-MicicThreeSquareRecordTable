import FastRange
namespace Micic.Center
theorem ok893247488p0 : check 893247488 640 1280 24576 51598 191 5 3682304 = true := by decide +kernel
theorem ok893247488p1 : check 893247489 640 1280 24576 51597 192 8 3682304 = true := by decide +kernel
theorem win893247488 : region 893247488 900612096 :=
  spanOK (base:=620756992) (k:=893247488) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok893247488p0 ok893247488p1
end Micic.Center
