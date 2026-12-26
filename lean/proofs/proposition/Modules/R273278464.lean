import FastRange
namespace Micic.Center
theorem ok273278464p0 : check 273278464 528 1056 16384 28426 230 5 2421504 = true := by decide +kernel
theorem ok273278464p1 : check 273278465 528 1056 16384 28425 231 8 2421504 = true := by decide +kernel
theorem win273278464 : region 273278464 278121472 :=
  spanOK (base:=268435456) (k:=273278464) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok273278464p0 ok273278464p1
end Micic.Center
