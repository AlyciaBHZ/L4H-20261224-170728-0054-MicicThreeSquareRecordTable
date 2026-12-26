import FastRange
namespace Micic.Center
theorem ok628121600p0 : check 628121600 656 1312 24576 43198 233 5 3682304 = true := by decide +kernel
theorem ok628121600p1 : check 628121601 656 1312 24576 43199 233 8 3682304 = true := by decide +kernel
theorem win628121600 : region 628121600 635486208 :=
  spanOK (base:=620756992) (k:=628121600) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok628121600p0 ok628121600p1
end Micic.Center
