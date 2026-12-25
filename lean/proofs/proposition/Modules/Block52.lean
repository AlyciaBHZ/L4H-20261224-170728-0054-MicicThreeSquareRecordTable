import Block51
namespace Micic
theorem win16777216 : region 16777216 29163520 := largeWindow (d:=4096) (l:=[1069]) (by decide) (by decide +kernel) (by decide +kernel)
theorem block52 : region 445 29163520 := concat block51 win16777216
end Micic
