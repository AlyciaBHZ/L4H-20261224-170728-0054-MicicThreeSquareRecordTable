import FastRange
namespace Micic.Center
theorem ok966893568p0 : check 966893568 640 1280 24576 53696 167 5 3092480 = true := by decide +kernel
theorem ok966893568p1 : check 966893569 640 1280 24576 53695 168 8 3092480 = true := by decide +kernel
theorem win966893568 : region 966893568 973078528 :=
  spanOK (base:=620756992) (k:=966893568) (len:=3092480)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok966893568p0 ok966893568p1
end Micic.Center
