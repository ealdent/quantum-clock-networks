import Init

/-!
Energy accounting and phase separation in the coarse-clock construction.
All identities are over arbitrary integer labels or natural energies.
No analytic estimates or assertions about probability distributions are
encoded here. The phase identity uses arbitrary real phase coordinates
represented abstractly by any commutative ring.
-/
namespace CoarseClock

theorem sumBound (js : List Nat) (L : Nat) (hj : ∀ j ∈ js, j < L) :
    js.sum ≤ js.length * (L-1) := by
  induction js with
  | nil => simp
  | cons a js ih =>
    have h := ih (fun j hm => hj j (List.mem_cons_of_mem a hm))
    have ha := hj a (by simp)
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def lastEnergy (js : List Nat) (L q : Nat) := js.length * (L-1) + q - js.sum

theorem shell (js : List Nat) {d L q : Nat} (hq : q < d) (hj : ∀ j ∈ js, j < L) :
    lastEnergy js L q < js.length * (L-1) + d ∧
    d-1-q + js.sum + lastEnergy js L q = js.length * (L-1) + d-1 := by
  have bound := sumBound js L hj
  unfold lastEnergy
  omega

theorem distinctLabel (js : List Nat) (L q q' : Nat) (hj : ∀ j ∈ js, j < L)
    (h : lastEnergy js L q = lastEnergy js L q') : q = q' := by
  have bound := sumBound js L hj
  unfold lastEnergy at h
  omega

open Lean.Grind
variable {R : Type} [CommRing R]

theorem shiftSum (pairs : List (R × R)) (z : R) :
    (pairs.map (fun v => v.1 * (v.2-z))).sum =
      (pairs.map (fun v => v.1 * v.2)).sum - (pairs.map Prod.fst).sum * z := by
  induction pairs with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]; grind

/-- Overall phase plus the mth error frequency and each relative error. -/
theorem phaseSplit (pairs : List (R × R)) (M top q θ z : R) :
    (top-q)*θ + (M+q-(pairs.map Prod.fst).sum)*z +
      (pairs.map (fun v => v.1*v.2)).sum =
    top*θ + M*z + q*(z-θ) + (pairs.map (fun v => v.1*(v.2-z))).sum := by
  rw [shiftSum]; grind

/-- The counting implication once error radii bound the reader offsets. -/
theorem sameBin (lo hi t R : Int) (readers : List Int)
    (left : lo < t-R) (right : t+R < hi)
    (close : ∀ x ∈ readers, t-R ≤ x ∧ x ≤ t+R) :
    ∀ x ∈ readers, lo < x ∧ x < hi := by
  intro x hx
  have := close x hx
  omega
end CoarseClock
