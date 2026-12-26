import FastRange
namespace Micic.Center
theorem ok365295616p0 : check 365295616 528 1056 16384 32924 200 5 2421504 = true := by decide +kernel
theorem ok365295616p1 : check 365295617 528 1056 16384 32925 199 8 2421504 = true := by decide +kernel
theorem win365295616 : region 365295616 370138624 :=
  spanOK (base:=268435456) (k:=365295616) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok365295616p0 ok365295616p1
end Micic.Center
