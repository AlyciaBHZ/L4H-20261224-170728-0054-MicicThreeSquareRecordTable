import FastRange
namespace Micic.Center
theorem ok907976704p0 : check 907976704 640 1280 24576 52024 190 5 3682304 = true := by decide +kernel
theorem ok907976704p1 : check 907976705 640 1280 24576 52025 189 8 3682304 = true := by decide +kernel
theorem win907976704 : region 907976704 915341312 :=
  spanOK (base:=620756992) (k:=907976704) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok907976704p0 ok907976704p1
end Micic.Center
