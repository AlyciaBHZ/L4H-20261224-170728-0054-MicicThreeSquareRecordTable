import FastRange
namespace Micic.Center
theorem ok565966336p0 : check 565966336 688 1376 18432 40962 248 5 3451136 = true := by decide +kernel
theorem ok565966336p1 : check 565966337 688 1376 18432 40961 248 8 3451136 = true := by decide +kernel
theorem win565966336 : region 565966336 572868608 :=
  spanOK (base:=545259520) (k:=565966336) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok565966336p0 ok565966336p1
end Micic.Center
