import FastRange
namespace Micic.Center
theorem ok790142976p0 : check 790142976 640 1280 24576 48508 203 5 3682304 = true := by decide +kernel
theorem ok790142976p1 : check 790142977 640 1280 24576 48507 204 8 3682304 = true := by decide +kernel
theorem win790142976 : region 790142976 797507584 :=
  spanOK (base:=620756992) (k:=790142976) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok790142976p0 ok790142976p1
end Micic.Center
