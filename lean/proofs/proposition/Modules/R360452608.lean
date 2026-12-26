import FastRange
namespace Micic.Center
theorem ok360452608p0 : check 360452608 528 1056 16384 32704 201 5 2421504 = true := by decide +kernel
theorem ok360452608p1 : check 360452609 528 1056 16384 32703 201 8 2421504 = true := by decide +kernel
theorem win360452608 : region 360452608 365295616 :=
  spanOK (base:=268435456) (k:=360452608) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok360452608p0 ok360452608p1
end Micic.Center
