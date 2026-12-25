import Block42
namespace Micic
theorem win1822720 : region 1822720 2129920 := wideWindow (d:=1088) (l:=[298]) (by decide) (by decide +kernel) (by decide +kernel)
theorem win2129920 : region 2129920 2424832 := wideWindow (d:=1152) (l:=[323]) (by decide) (by decide +kernel) (by decide +kernel)
theorem win2424832 : region 2424832 3801088 := wideWindow (d:=1536) (l:=[357]) (by decide) (by decide +kernel) (by decide +kernel)
theorem block45 : region 445 3801088 := (concat (concat (concat block42 win1822720) win2129920) win2424832)
end Micic
