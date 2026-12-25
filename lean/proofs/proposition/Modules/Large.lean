import Block50
namespace Micic
def largeCubes (n : ℕ) : List ℕ → ℕ
| [] => stripe 24
| a::l => cube a n ||| largeCubes n l

theorem largeCubesSound {n k : ℕ} {l : List ℕ} (bad : ¬4 ∣ k) (seven : k%8 ≠ 7)
    (h : (largeCubes n l).testBit k = true) : covered k n := by
  induction l with
  | nil => exact False.elim ((validStripe (n:=24) h).elim bad seven)
  | cons a l ih =>
    rw [largeCubes,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim cubeSound ih
def largeOk (a b d : ℕ) (l : List ℕ) :=
  (largeCubes d l >>> (a+1)) % (2^(b-a)) == 2^(b-a)-1


theorem largeWindow {a b d : ℕ} {l : List ℕ} (pos : 0 < a) (p : (a,d) ∈ rows)
    (c : largeOk a b d l = true) : region a b := by
  intro k u v h w
  refine ⟨(a,d),p,pos,u,?_⟩
  apply largeCubesSound (l:=l) h w
  unfold largeOk at c
  have g := congrArg (fun m : ℕ => m.testBit (k-(a+1))) (eq_of_beq c)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    show a+1+(k-(a+1))=k by omega,decide_eq_true (by omega : k-(a+1)<b-a)] at g
  simpa using g
end Micic
