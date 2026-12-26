import FastRange
namespace Micic.Center
theorem ok268435456p0 : check 268435456 528 1056 16384 28168 233 5 2421504 = true := by decide +kernel
theorem ok268435456p1 : check 268435457 528 1056 16384 28169 232 8 2421504 = true := by decide +kernel
theorem win268435456 : region 268435456 273278464 :=
  spanOK (base:=268435456) (k:=268435456) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok268435456p0 ok268435456p1
end Micic.Center
