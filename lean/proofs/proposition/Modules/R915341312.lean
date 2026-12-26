import FastRange
namespace Micic.Center
theorem ok915341312p0 : check 915341312 640 1280 24576 52236 189 5 3682304 = true := by decide +kernel
theorem ok915341312p1 : check 915341313 640 1280 24576 52237 188 8 3682304 = true := by decide +kernel
theorem win915341312 : region 915341312 922705920 :=
  spanOK (base:=620756992) (k:=915341312) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok915341312p0 ok915341312p1
end Micic.Center
