import FastRange
namespace Micic.Center
theorem ok687038464p0 : check 687038464 640 1280 24576 45208 218 5 3682304 = true := by decide +kernel
theorem ok687038464p1 : check 687038465 640 1280 24576 45207 218 8 3682304 = true := by decide +kernel
theorem win687038464 : region 687038464 694403072 :=
  spanOK (base:=620756992) (k:=687038464) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok687038464p0 ok687038464p1
end Micic.Center
