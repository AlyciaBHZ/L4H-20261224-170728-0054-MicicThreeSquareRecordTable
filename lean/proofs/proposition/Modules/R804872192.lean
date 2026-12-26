import FastRange
namespace Micic.Center
theorem ok804872192p0 : check 804872192 640 1280 24576 48962 201 5 3682304 = true := by decide +kernel
theorem ok804872192p1 : check 804872193 640 1280 24576 48961 202 8 3682304 = true := by decide +kernel
theorem win804872192 : region 804872192 812236800 :=
  spanOK (base:=620756992) (k:=804872192) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok804872192p0 ok804872192p1
end Micic.Center
