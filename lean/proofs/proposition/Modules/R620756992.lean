import FastRange
namespace Micic.Center
theorem ok620756992p0 : check 620756992 640 1280 24576 42952 229 5 3682304 = true := by decide +kernel
theorem ok620756992p1 : check 620756993 640 1280 24576 42953 229 8 3682304 = true := by decide +kernel
theorem win620756992 : region 620756992 628121600 :=
  spanOK (base:=620756992) (k:=620756992) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok620756992p0 ok620756992p1
end Micic.Center
