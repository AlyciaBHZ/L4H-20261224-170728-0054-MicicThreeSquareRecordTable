import FastRange
namespace Micic.Center
theorem ok952164352p0 : check 952164352 640 1280 24576 53282 186 5 3682304 = true := by decide +kernel
theorem ok952164352p1 : check 952164353 640 1280 24576 53283 185 8 3682304 = true := by decide +kernel
theorem win952164352 : region 952164352 959528960 :=
  spanOK (base:=620756992) (k:=952164352) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok952164352p0 ok952164352p1
end Micic.Center
