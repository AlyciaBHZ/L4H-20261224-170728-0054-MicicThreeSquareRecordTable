import FastRange
namespace Micic.Center
theorem ok326551552p0 : check 326551552 528 1056 16384 31110 211 5 2421504 = true := by decide +kernel
theorem ok326551552p1 : check 326551553 528 1056 16384 31109 211 8 2421504 = true := by decide +kernel
theorem win326551552 : region 326551552 331394560 :=
  spanOK (base:=268435456) (k:=326551552) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok326551552p0 ok326551552p1
end Micic.Center
