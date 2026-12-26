import FastRange
namespace Micic.Center
theorem ok672309248p0 : check 672309248 640 1280 24576 44716 220 5 3682304 = true := by decide +kernel
theorem ok672309248p1 : check 672309249 640 1280 24576 44717 220 8 3682304 = true := by decide +kernel
theorem win672309248 : region 672309248 679673856 :=
  spanOK (base:=620756992) (k:=672309248) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok672309248p0 ok672309248p1
end Micic.Center
