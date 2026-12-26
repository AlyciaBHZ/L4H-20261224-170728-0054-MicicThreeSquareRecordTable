import FastRange
namespace Micic.Center
theorem ok642850816p0 : check 642850816 640 1280 24576 43716 226 5 3682304 = true := by decide +kernel
theorem ok642850816p1 : check 642850817 640 1280 24576 43717 225 8 3682304 = true := by decide +kernel
theorem win642850816 : region 642850816 650215424 :=
  spanOK (base:=620756992) (k:=642850816) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok642850816p0 ok642850816p1
end Micic.Center
