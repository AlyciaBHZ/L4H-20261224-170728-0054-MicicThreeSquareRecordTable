import FastRange
namespace Micic.Center
theorem ok384667648p0 : check 384667648 528 1056 16384 33796 194 5 2421504 = true := by decide +kernel
theorem ok384667648p1 : check 384667649 528 1056 16384 33795 195 8 2421504 = true := by decide +kernel
theorem win384667648 : region 384667648 389510656 :=
  spanOK (base:=268435456) (k:=384667648) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok384667648p0 ok384667648p1
end Micic.Center
