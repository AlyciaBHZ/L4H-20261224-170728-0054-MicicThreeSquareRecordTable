import Block54
namespace Micic

def thin (x n : ℕ) (l : List ℕ) :=
  l.foldr (fun a b => (1 <<< a) ||| b) (cube x n ||| stripe 24)

theorem thinSound {k x n d : ℕ} {l : List ℕ} (le : n ≤ d) (bad : ¬4 ∣ k)
    (seven : k%8 ≠ 7) (valid : ∀ j ∈ l, covered j d)
    (h : (thin x n l).testBit k = true) : covered k d := by
  induction l with
  | nil =>
    change (cube x n ||| stripe 24).testBit k = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨u,v,w,p,g⟩ := cubeSound h
      exact ⟨u,v,w,p,g.trans le⟩
    exact False.elim ((validStripe (n:=24) h).elim bad seven)
  | cons j l ih =>
    change ((1 <<< j) ||| thin x n l).testBit k = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
    rcases h with h|h
    · simp at h
      subst k
      exact valid j (by simp)
    exact ih (fun a ha => valid a (List.mem_cons_of_mem _ ha)) h

def thinOk (x n a b : ℕ) (l : List ℕ) :=
  (thin x n l >>> (a+1)) % (2^(b-a)) == 2^(b-a)-1

theorem thinWindow {a b d x n : ℕ} {l : List ℕ} (pos : 0 < a) (p : (a,d) ∈ rows)
    (le : n ≤ d) (v : ∀ j ∈ l, covered j d)
    (c : thinOk x n a b l = true) : region a b := by
  intro k u q h w
  refine ⟨(a,d),p,pos,u,?_⟩
  apply thinSound (x:=x) le h w v
  unfold thinOk at c
  have g := congrArg (fun m : ℕ => m.testBit (k-(a+1))) (eq_of_beq c)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    show a+1+(k-(a+1))=k by omega,decide_eq_true (by omega : k-(a+1)<b-a)] at g
  simpa using g
end Micic
