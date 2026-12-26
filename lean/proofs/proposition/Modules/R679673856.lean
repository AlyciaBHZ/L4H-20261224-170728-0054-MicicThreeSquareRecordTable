import FastRange
namespace Micic.Center
theorem ok679673856p0 : check 679673856 640 1280 24576 44962 219 5 3682304 = true := by decide +kernel
theorem ok679673856p1 : check 679673857 640 1280 24576 44963 219 8 3682304 = true := by decide +kernel
theorem win679673856 : region 679673856 687038464 :=
  spanOK (base:=620756992) (k:=679673856) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok679673856p0 ok679673856p1
end Micic.Center
