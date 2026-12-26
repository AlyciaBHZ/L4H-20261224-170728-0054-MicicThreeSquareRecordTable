import FastRange
namespace Micic.Center
theorem ok433097728p0 : check 433097728 528 1056 16384 35880 184 5 2421504 = true := by decide +kernel
theorem ok433097728p1 : check 433097729 528 1056 16384 35881 183 8 2421504 = true := by decide +kernel
theorem win433097728 : region 433097728 437940736 :=
  spanOK (base:=268435456) (k:=433097728) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok433097728p0 ok433097728p1
end Micic.Center
