import Wide
namespace Micic
theorem win950272 : region 950272 1048576 := wideWindow (d:=896) (l:=[143]) (by decide) (by decide +kernel) (by decide +kernel)
theorem win1048576 : region 1048576 1822720 := wideWindow (d:=1024) (l:=[267]) (by decide) (by decide +kernel) (by decide +kernel)
theorem block42 : region 445 1822720 := (concat (concat block40 win950272) win1048576)
end Micic
