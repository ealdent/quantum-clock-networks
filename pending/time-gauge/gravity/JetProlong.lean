import JetTests

/-!
# From displacements to all radial derivatives

Each site carries a radial label and the derivatives of two fields to all
orders. The total radial derivative advances every jet index, and advances
each label at unit speed. A deformation leaves labels fixed. Its action on
higher derivatives is the prolongation of its action at order zero.
-/

noncomputable section
namespace JetTest

open Filter
open scoped Topology ContDiff

abbrev Index (I : Type) := I × Option (Bool × ℕ)
abbrev Jets (I : Type) := Space (Index I)
abbrev Head (I : Type) := I → Bool → Jets I → ℝ

variable {I : Type} {K : Patch (Index I)} {x : Jets I} {P Q R : Head I}

def label (i : I) : Index I := (i, none)
def atJet (i : I) (b : Bool) (n : ℕ) : Index I := (i, some (b, n))

def radial (x : Jets I) : Jets I
  | (_, none) => 1
  | (i, some (b, n)) => x (atJet i b (n + 1))

theorem radial_field (K : Patch (Index I)) : Field K radial := by
  rintro ⟨i, _ | ⟨b, n⟩⟩
  · exact Test.const 1
  · exact Test.coord _

def total (n : ℕ) (a : Jets I → ℝ) := (δ radial)^[n] a

theorem total_next (n : ℕ) (a : Jets I → ℝ) : total (n + 1) a = δ radial (total n a) :=
  Function.iterate_succ_apply' _ _ _

theorem Test.total {a : Jets I → ℝ} (ha : Test K a) (n : ℕ) :
    Test K (JetTest.total n a) := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [total_next]; exact ih.along (radial_field K)

def Regular (K : Patch (Index I)) (P : Head I) := ∀ i b, Test K (P i b)

def prolong (P : Head I) (x : Jets I) : Jets I
  | (_, none) => 0
  | (i, some (b, n)) => total n (P i b) x

theorem Regular.field (h : Regular K P) : Field K (prolong P) := by
  rintro ⟨i, _ | ⟨b, n⟩⟩
  · exact Test.const 0
  · exact (h i b).total n

/-- The radial derivative and a prolonged deformation commute identically. -/
theorem radial_response (K : Patch (Index I)) (P : Head I) :
    Response K radial (prolong P) 0 := by
  rintro x _ ⟨i, _ | ⟨b, n⟩⟩
  · change δ _ (fun _ => 1) x - δ _ (fun _ => 0) x = 0
    rw [δ_const, δ_const, sub_zero]
  · change δ (prolong P) (fun y => y (atJet i b (n + 1))) x -
      δ radial (total n (P i b)) x = 0
    rw [δ_coord]
    change total (n+1) (P i b) x - _ = _
    rw [total_next, sub_self]

theorem Test.evolution {a : Jets I → ℝ} (ha : Test K a) (hp : Regular K P)
    (hx : x ∈ K.good) :
    δ (prolong P) (δ radial a) x = δ radial (δ (prolong P) a) x := by
  apply sub_eq_zero.mp
  rw [ha.commute (radial_field K) hp.field (radial_response K P) hx, δ_zero]

def AtZero (K : Patch (Index I)) (P Q R : Head I) : Prop :=
  ∀ i b x, x ∈ K.good → δ (prolong Q) (P i b) x - δ (prolong P) (Q i b) x = R i b x

/-- Checking the order-zero displacements suffices, even for a
field-dependent output smearing. Spatial derivatives of that smearing
are included automatically. -/
theorem all_orders (hp : Regular K P) (hq : Regular K Q) (h : AtZero K P Q R) :
    Response K (prolong P) (prolong Q) (prolong R) := by
  rintro x hx ⟨i, _ | ⟨b, n⟩⟩
  · change δ _ (fun _ => 0) x - δ _ (fun _ => 0) x = 0
    rw [δ_const, δ_const, sub_zero]
  · change δ (prolong Q) (total n (P i b)) x - δ (prolong P) (total n (Q i b)) x =
      total n (R i b) x
    induction n generalizing x with
    | zero => exact h i b x hx
    | succ n ih =>
      rw [total_next, total_next, total_next,
        ((hp i b).total n).evolution hq hx, ((hq i b).total n).evolution hp hx,
        ← (((hp i b).total n).along hq.field).δ_sub (((hq i b).total n).along hp.field) hx]
      exact δ_congr radial hx ih

/-- Operator equality on the same space of functions for every displacement. -/
theorem quantize (hp : Regular K P) (hq : Regular K Q) (hr : Regular K R)
    (h : AtZero K P Q R) (p : Wave K) :
    momentum hp.field (momentum hq.field p) - momentum hq.field (momentum hp.field p) =
      Complex.I • momentum hr.field p :=
  quantum hp.field hq.field hr.field (all_orders hp hq h) p

/-- Sample smooth fields at a finite list of labels translated by s. -/
def sample (r : I → ℝ) (f : Bool → ℝ → ℝ) (s : ℝ) : Jets I
  | (i, none) => r i + s
  | (i, some (b, n)) => deriv^[n] (f b) (r i + s)

theorem sample_deriv (r : I → ℝ) {f : Bool → ℝ → ℝ}
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (s : ℝ) (j : Index I) :
    HasDerivAt (fun t => sample r f t j) (radial (sample r f s) j) s := by
  rcases j with ⟨i, _ | ⟨b, n⟩⟩
  · exact (hasDerivAt_id' s).const_add (r i)
  · change HasDerivAt (fun t => deriv^[n] (f b) (r i + t)) (deriv^[n+1] (f b) (r i + s)) s
    rw [Function.iterate_succ_apply']
    have h := ((ContDiff.iterate_deriv n (hf b)).differentiable (by simp) (r i + s)).hasDerivAt
    simpa only [one_mul, mul_one, Function.comp_def] using
      h.comp s ((hasDerivAt_id' s).const_add (r i))

theorem sampled_total {a : Jets I → ℝ} (ha : Test K a) (r : I → ℝ) {f : Bool → ℝ → ℝ}
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (good : ∀ s, sample r f s ∈ K.good)
    (n : ℕ) (s : ℝ) :
    total n a (sample r f s) = deriv^[n] (fun t => a (sample r f t)) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [total_next, Function.iterate_succ_apply', ← funext ih]
    exact ((ha.total n).curve (P := radial) (good s) (Eventually.of_forall good)
      (sample_deriv r hf s)).deriv.symm

/-- At actual samples, prolongation gives exactly the radial derivatives
of the displacement, without a formal truncation of the jet sequence. -/
theorem sampled_prolong (hp : Regular K P) (r : I → ℝ) {f : Bool → ℝ → ℝ}
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (good : ∀ s, sample r f s ∈ K.good)
    (i : I) (b : Bool) (n : ℕ) (s : ℝ) :
    prolong P (sample r f s) (atJet i b n) =
      deriv^[n] (fun t => P i b (sample r f t)) s :=
  sampled_total (hp i b) r hf good n s

#print axioms radial_response
#print axioms all_orders
#print axioms quantize
#print axioms sampled_prolong
end JetTest
