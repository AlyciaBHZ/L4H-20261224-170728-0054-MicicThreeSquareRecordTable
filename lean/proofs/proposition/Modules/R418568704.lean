import FastRange
namespace Micic.Center
theorem ok418568704p0 : check 418568704 528 1056 16384 35268 187 5 2421504 = true := by decide +kernel
theorem ok418568704p1 : check 418568705 528 1056 16384 35269 186 8 2421504 = true := by decide +kernel
theorem win418568704 : region 418568704 423411712 :=
  spanOK (base:=268435456) (k:=418568704) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok418568704p0 ok418568704p1
end Micic.Center
