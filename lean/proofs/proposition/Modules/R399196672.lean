import FastRange
namespace Micic.Center
theorem ok399196672p0 : check 399196672 528 1056 16384 34434 191 5 2421504 = true := by decide +kernel
theorem ok399196672p1 : check 399196673 528 1056 16384 34435 191 8 2421504 = true := by decide +kernel
theorem win399196672 : region 399196672 404039680 :=
  spanOK (base:=268435456) (k:=399196672) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok399196672p0 ok399196672p1
end Micic.Center
