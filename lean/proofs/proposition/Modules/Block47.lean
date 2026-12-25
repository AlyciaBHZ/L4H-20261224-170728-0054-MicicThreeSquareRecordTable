import Block45
namespace Micic
theorem win3801088 : region 3801088 4194304 := wideWindow (d:=1792) (l:=[286]) (by decide) (by decide +kernel) (by decide +kernel)
theorem win4194304 : region 4194304 7290880 := wideWindow (d:=2048) (l:=[534]) (by decide) (by decide +kernel) (by decide +kernel)
theorem block47 : region 445 7290880 := (concat (concat block45 win3801088) win4194304)
end Micic
