import FastRange
namespace Micic.Center
theorem ok723861504p0 : check 723861504 640 1280 24576 46414 212 5 3682304 = true := by decide +kernel
theorem ok723861504p1 : check 723861505 640 1280 24576 46413 212 8 3682304 = true := by decide +kernel
theorem win723861504 : region 723861504 731226112 :=
  spanOK (base:=620756992) (k:=723861504) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok723861504p0 ok723861504p1
end Micic.Center
