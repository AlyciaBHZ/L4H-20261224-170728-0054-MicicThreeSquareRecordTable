import FastRange
namespace Micic.Center
theorem ok959528960p0 : check 959528960 640 1280 24576 53490 184 5 3682304 = true := by decide +kernel
theorem ok959528960p1 : check 959528961 640 1280 24576 53489 185 8 3682304 = true := by decide +kernel
theorem win959528960 : region 959528960 966893568 :=
  spanOK (base:=620756992) (k:=959528960) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok959528960p0 ok959528960p1
end Micic.Center
