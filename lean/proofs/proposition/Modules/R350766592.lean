import FastRange
namespace Micic.Center
theorem ok350766592p0 : check 350766592 528 1056 16384 32256 204 5 2421504 = true := by decide +kernel
theorem ok350766592p1 : check 350766593 528 1056 16384 32257 203 8 2421504 = true := by decide +kernel
theorem win350766592 : region 350766592 355609600 :=
  spanOK (base:=268435456) (k:=350766592) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok350766592p0 ok350766592p1
end Micic.Center
