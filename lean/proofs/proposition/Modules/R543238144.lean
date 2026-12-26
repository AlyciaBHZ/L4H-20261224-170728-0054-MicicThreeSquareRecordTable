import FastRange
namespace Micic.Center
theorem ok543238144p0 : check 543238144 544 1088 17408 40214 116 5 1010688 = true := by decide +kernel
theorem ok543238144p1 : check 543238145 544 1088 17408 40213 116 8 1010688 = true := by decide +kernel
theorem win543238144 : region 543238144 545259520 :=
  spanOK (base:=466616320) (k:=543238144) (len:=1010688)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok543238144p0 ok543238144p1
end Micic.Center
