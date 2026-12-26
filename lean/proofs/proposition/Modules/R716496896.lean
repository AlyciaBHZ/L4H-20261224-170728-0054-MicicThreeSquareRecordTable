import FastRange
namespace Micic.Center
theorem ok716496896p0 : check 716496896 640 1280 24576 46174 214 5 3682304 = true := by decide +kernel
theorem ok716496896p1 : check 716496897 640 1280 24576 46175 213 8 3682304 = true := by decide +kernel
theorem win716496896 : region 716496896 723861504 :=
  spanOK (base:=620756992) (k:=716496896) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok716496896p0 ok716496896p1
end Micic.Center
