import FastRange
namespace Micic.Center
theorem ok423411712p0 : check 423411712 528 1056 16384 35474 185 5 2421504 = true := by decide +kernel
theorem ok423411712p1 : check 423411713 528 1056 16384 35473 186 8 2421504 = true := by decide +kernel
theorem win423411712 : region 423411712 428254720 :=
  spanOK (base:=268435456) (k:=423411712) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok423411712p0 ok423411712p1
end Micic.Center
