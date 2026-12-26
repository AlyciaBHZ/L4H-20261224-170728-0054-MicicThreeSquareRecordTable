import FastRange
namespace Micic.Center
theorem ok900612096p0 : check 900612096 640 1280 24576 51812 190 5 3682304 = true := by decide +kernel
theorem ok900612096p1 : check 900612097 640 1280 24576 51811 191 8 3682304 = true := by decide +kernel
theorem win900612096 : region 900612096 907976704 :=
  spanOK (base:=620756992) (k:=900612096) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok900612096p0 ok900612096p1
end Micic.Center
