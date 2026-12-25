import Block47
namespace Micic
theorem win7290880 : region 7290880 8519680 := wideWindow (d:=2176) (l:=[597]) (by decide) (by decide +kernel) (by decide +kernel)
theorem win8519680 : region 8519680 9699328 := wideWindow (d:=2304) (l:=[646]) (by decide) (by decide +kernel) (by decide +kernel)
theorem win9699328 : region 9699328 15204352 := wideWindow (d:=3072) (l:=[715]) (by decide) (by decide +kernel) (by decide +kernel)
theorem block50 : region 445 15204352 := (concat (concat (concat block47 win7290880) win8519680) win9699328)
end Micic
