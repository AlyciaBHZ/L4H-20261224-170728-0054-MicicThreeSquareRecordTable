import Large
namespace Micic
theorem win15204352 : region 15204352 16777216 := largeWindow (d:=3584) (l:=[572]) (by decide) (by decide +kernel) (by decide +kernel)
theorem block51 : region 445 16777216 := concat block50 win15204352
end Micic
