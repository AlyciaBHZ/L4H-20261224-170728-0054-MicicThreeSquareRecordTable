import FastRange
namespace Micic.Center
theorem ok485771776p0 : check 485771776 544 1088 17408 38010 208 5 3192576 = true := by decide +kernel
theorem ok485771776p1 : check 485771777 544 1088 17408 38009 208 8 3192576 = true := by decide +kernel
theorem win485771776 : region 485771776 492156928 :=
  spanOK (base:=466616320) (k:=485771776) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok485771776p0 ok485771776p1
end Micic.Center
