import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
A Boolean phase on the cube gives an equal-weight signed state. A guarded
flip can constrain the relative sign across a subset of the edges in one
direction. The guard must agree on the two ends of an edge. Connectivity
of the enabled edges suffices for uniqueness, even if the guarded terms
do not commute.
-/
noncomputable section
namespace ClockNetwork.StillGround
open ComplexConjugate Finset

abbrev Cube (I : Type) := I → Bool
abbrev Ket (I : Type) := Cube I → ℂ

variable {I : Type} [DecidableEq I]

def sign (b : Bool) : ℂ := if b then -1 else 1

def flip (i : I) (x : Cube I) : Cube I := fun j => if j = i then !(x j) else x j

@[simp] theorem flip_flip (i : I) (x : Cube I) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

@[simp] theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

@[simp] theorem sign_real (b : Bool) : conj (sign b) = sign b := by
  cases b <;> simp [sign]

theorem sign_xor (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> simp [sign]

variable (φ : Cube I → Bool) (guard : I → Cube I → Bool)

def Stable : Prop := ∀ i x, guard i (flip i x) = guard i x

def Connected : Prop := ∀ g : Ket I,
  (∀ i x, guard i x = true → g (flip i x) = g x) → ∃ c : ℂ, ∀ x, g x = c

def phase (i : I) (x : Cube I) := sign (φ x) * sign (φ (flip i x))

def S (i : I) (f : Ket I) : Ket I := fun x => phase φ i x * f (flip i x)

/-- A disabled edge acts as identity so its penalty vanishes. -/
def G (i : I) (f : Ket I) : Ket I := fun x => if guard i x then S φ i f x else f x

def P (i : I) (f : Ket I) : Ket I := fun x => (f x - G φ guard i f x) / 2

theorem phase_omit (ψ : Cube I → Bool) (i : I) (x : Cube I)
    (h : ψ (flip i x) = ψ x) :
    phase (fun y => φ y ^^ ψ y) i x = phase φ i x := by
  simp only [phase, h, sign_xor]
  rw [mul_mul_mul_comm, sign_sq, mul_one]

theorem flip_involutive (i : I) (f : Ket I) : S φ i (S φ i f) = f := by
  funext x
  simp only [S, phase, flip_flip, mul_assoc]
  rw [← mul_assoc (sign (φ (flip i x))), sign_sq, one_mul,
    ← mul_assoc, sign_sq, one_mul]

theorem flip_commute (i j : I) (f : Ket I) : S φ i (S φ j f) = S φ j (S φ i f) := by
  have comm (x : Cube I) : flip j (flip i x) = flip i (flip j x) := by
    funext k
    by_cases e : k = i <;> by_cases h : k = j <;> simp [flip, e, h] <;> grind
  funext x
  simp only [S, phase, comm, mul_assoc]
  rw [← mul_assoc (sign (φ (flip i x))), sign_sq, one_mul,
      ← mul_assoc (sign (φ (flip j x))), sign_sq, one_mul]

theorem guarded_involutive (i : I) (f : Ket I) (hs : Stable guard) :
    G φ guard i (G φ guard i f) = f := by
  funext x
  by_cases h : guard i x = true
  · simpa only [G, S, hs i x, h, if_true] using congrFun (flip_involutive φ i f) x
  · simp [G, h]

theorem projector (i : I) (f : Ket I) (hs : Stable guard) :
    P φ guard i (P φ guard i f) = P φ guard i f := by
  funext x
  have h : G φ guard i (P φ guard i f) x =
      (G φ guard i f x - G φ guard i (G φ guard i f) x) / 2 := by
    simp only [G, S, P]
    split <;> ring
  rw [P, h, guarded_involutive φ guard i f hs, P]
  ring

variable [Fintype I]

def bracket (f g : Ket I) : ℂ := ∑ x, conj (f x) * g x
def mass (f : Ket I) : ℝ := ∑ x, Complex.normSq (f x)
def H (f : Ket I) : Ket I := fun x => ∑ i, P φ guard i f x
def energy (f : Ket I) : ℝ := (bracket f (H φ guard f)).re

theorem guarded_hermitian (i : I) (f g : Ket I) (hs : Stable guard) :
    bracket f (G φ guard i g) = bracket (G φ guard i f) g := by
  let r := fun x => if guard i x then flip i x else x
  have hr : Function.Involutive r := by
    intro x
    by_cases h : guard i x = true <;> simp [r, h, hs i x]
  let e : Cube I ≃ Cube I := ⟨r, r, hr, hr⟩
  unfold bracket
  rw [← Equiv.sum_comp e (fun x => conj (G φ guard i f x) * g x)]
  apply sum_congr rfl
  intro x _
  by_cases h : guard i x = true
  · simp [e, r, G, S, phase, hs i x, h]
    ring
  · simp [e, r, G, h]

theorem hermitian_P (i : I) (f g : Ket I) (hs : Stable guard) :
    bracket f (P φ guard i g) = bracket (P φ guard i f) g := by
  have e := guarded_hermitian φ guard i f g hs
  simp only [bracket, P, map_div₀, map_sub, map_ofNat, mul_div_assoc', div_mul_eq_mul_div,
    mul_sub, sub_mul] at e ⊢
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [e]

theorem bracket_H (f g : Ket I) :
    bracket f (H φ guard g) = ∑ i, bracket f (P φ guard i g) := by
  simp only [bracket, H, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem hermitian_H (f g : Ket I) (hs : Stable guard) :
    bracket f (H φ guard g) = bracket (H φ guard f) g := by
  rw [bracket_H]
  simp_rw [fun i => hermitian_P φ guard i f g hs]
  simp only [bracket, H, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem mass_eq (f : Ket I) : bracket f f = (mass f : ℂ) := by
  simp [bracket, mass, Complex.normSq_eq_conj_mul_self]

theorem mass_nonneg (f : Ket I) : 0 ≤ mass f :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem mass_zero_iff (f : Ket I) : mass f = 0 ↔ f = 0 := by
  rw [mass, sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp [funext_iff]

theorem energy_eq (f : Ket I) (hs : Stable guard) :
    energy φ guard f = ∑ i, mass (P φ guard i f) := by
  unfold energy
  rw [bracket_H, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [← Complex.ofReal_re (mass _), ← mass_eq, ← hermitian_P φ guard i f _ hs,
    projector φ guard i f hs]

theorem positive (f : Ket I) (hs : Stable guard) : 0 ≤ energy φ guard f := by
  rw [energy_eq φ guard f hs]
  exact sum_nonneg fun _ _ => mass_nonneg _

theorem frustration_free (f : Ket I) (hs : Stable guard) :
    energy φ guard f = 0 ↔ ∀ i, P φ guard i f = 0 := by
  rw [energy_eq φ guard f hs, sum_eq_zero_iff_of_nonneg (fun _ _ => mass_nonneg _)]
  simp [mass_zero_iff]

omit [Fintype I] in
theorem edge_iff (f : Ket I) :
    (∀ i, P φ guard i f = 0) ↔
    ∀ i x, guard i x = true → sign (φ (flip i x)) * f (flip i x) = sign (φ x) * f x := by
  constructor
  · intro h i x hx
    have z : f x = sign (φ x) * sign (φ (flip i x)) * f (flip i x) := by
      simpa [P, G, S, phase, hx, sub_eq_zero] using congrFun (h i) x
    rw [z, mul_assoc (sign (φ x)) (sign (φ (flip i x))), ← mul_assoc, sign_sq, one_mul]
  · intro h i
    funext x
    by_cases hx : guard i x = true
    · simp only [P, G, S, phase, hx, if_true, Pi.zero_apply]
      rw [mul_assoc, h i x hx, ← mul_assoc, sign_sq, one_mul, sub_self, zero_div]
    · simp [P, G, hx]

omit [Fintype I] in
theorem ground_iff (f : Ket I) (hc : Connected guard) :
    (∀ i, P φ guard i f = 0) ↔ ∃ c : ℂ, ∀ x, f x = c * sign (φ x) := by
  rw [edge_iff]
  constructor
  · intro h
    obtain ⟨c, h'⟩ := hc (fun x => sign (φ x) * f x) h
    refine ⟨c, fun x => ?_⟩
    rw [← h' x, mul_comm, ← mul_assoc, sign_sq, one_mul]
  · rintro ⟨c, h⟩ i x _
    rw [h, h, mul_comm c, mul_comm c, ← mul_assoc, ← mul_assoc, sign_sq, sign_sq]

theorem energy_zero_iff (f : Ket I) (hs : Stable guard) (hc : Connected guard) :
    energy φ guard f = 0 ↔ ∃ c : ℂ, ∀ x, f x = c * sign (φ x) :=
  (frustration_free φ guard f hs).trans (ground_iff φ guard f hc)

theorem kernel_energy (f : Ket I) (hs : Stable guard) :
    H φ guard f = 0 ↔ energy φ guard f = 0 := by
  constructor
  · intro h
    simp [energy, h, bracket]
  · intro h
    have hh := (frustration_free φ guard f hs).mp h
    funext x
    simp [H, hh]

theorem kernel_iff (f : Ket I) (hs : Stable guard) (hc : Connected guard) :
    H φ guard f = 0 ↔ ∃ c : ℂ, ∀ x, f x = c * sign (φ x) :=
  (kernel_energy φ guard f hs).trans (energy_zero_iff φ guard f hs hc)

/-- Coordinates with unconditional flips can be changed in any order. -/
theorem invariant_outside (J : I → Prop) (g : Ket I)
    (hg : ∀ j, J j → ∀ x, g (flip j x) = g x)
    (x y : Cube I) (he : ∀ j, ¬J j → x j = y j) : g x = g y := by
  let z := fun s : Finset I => fun j => if j ∈ s then x j else y j
  have hz (s : Finset I) : g (z s) = g y := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hi ih =>
      by_cases h : x i = y i
      · have e : z (insert i s) = z s := by
          funext j
          by_cases e : j = i <;> simp [z, e, h, hi]
        rw [e, ih]
      · have e : z (insert i s) = flip i (z s) := by
          have hn : x i = !(y i) := by cases h₁ : x i <;> cases h₂ : y i <;> simp_all
          funext j
          by_cases e : j = i <;> simp [z, flip, e, hi, hn]
        rw [e, hg i (by_contra fun hj => h (he i hj)), ih]
  simpa [z] using hz univ

theorem connected_base (i : I) (h : guard i (fun _ => false) = true)
    (hu : ∀ j, j ≠ i → ∀ x, guard j x = true) : Connected guard := by
  intro g hg
  let y : Cube I := fun _ => false
  refine ⟨g y, fun x => ?_⟩
  have aux := invariant_outside (fun j => j ≠ i) g (fun j hj v => hg j v (hu j hj v)) x
  cases e : x i with
  | false => exact aux y (by simpa [y] using e)
  | true => exact (aux (flip i y) (by simpa [flip, y] using e)).trans (hg i y h)

/-- If the q flip is omitted, each q slice is still connected. -/
theorem connected_slice (i q : I) (hne : i ≠ q)
    (h : ∀ b : Bool, guard i (fun j => if j = q then b else false) = true)
    (hu : ∀ j, j ≠ i → j ≠ q → ∀ x, guard j x = true)
    (g : Ket I) (hg : ∀ j x, j ≠ q → guard j x = true → g (flip j x) = g x) :
    ∃ c : Bool → ℂ, ∀ x, g x = c (x q) := by
  let y := fun b : Bool => fun j => if j = q then b else false
  refine ⟨fun b => g (y b), fun x => ?_⟩
  have aux := invariant_outside (fun j => j ≠ i ∧ j ≠ q) g
    (fun j hj v => hg j v hj.2 (hu j hj.1 hj.2 v)) x
  cases e : x i with
  | false =>
    apply aux
    intro j hj
    by_cases a : j = i
    · simp [a, y, hne, e]
    · simp [show j = q by by_contra hq; exact hj ⟨a, hq⟩, y]
  | true =>
    refine (aux (flip i (y (x q))) ?_).trans (hg i _ hne (h _))
    intro j hj
    by_cases a : j = i
    · simp [a, y, hne, e, flip]
    · simp [show j = q by by_contra hq; exact hj ⟨a, hq⟩, y, flip, Ne.symm hne]

theorem slice_energy_iff (f : Ket I) (hs : Stable guard)
    (i q : I) (hne : i ≠ q) (hq : ∀ x, guard q x = false)
    (h : ∀ b : Bool, guard i (fun j => if j = q then b else false) = true)
    (hu : ∀ j, j ≠ i → j ≠ q → ∀ x, guard j x = true) :
    energy φ guard f = 0 ↔ ∃ c : Bool → ℂ, ∀ x, f x = c (x q) * sign (φ x) := by
  rw [frustration_free φ guard f hs, edge_iff]
  constructor
  · intro he
    obtain ⟨c, h'⟩ := connected_slice guard i q hne h hu
      (fun x => sign (φ x) * f x) (fun j x _ => he j x)
    refine ⟨c, fun x => ?_⟩
    rw [← h' x, mul_comm, ← mul_assoc, sign_sq, one_mul]
  · rintro ⟨c, he⟩ j x hx
    have e : q ≠ j := by rintro rfl; simp [hq] at hx
    have ef : flip j x q = x q := by simp [flip, e]
    rw [he, he, ef, mul_comm (c _), mul_comm (c _), ← mul_assoc, ← mul_assoc, sign_sq, sign_sq]

theorem slice_kernel_iff (f : Ket I) (hs : Stable guard)
    (i q : I) (hne : i ≠ q) (hq : ∀ x, guard q x = false)
    (h : ∀ b : Bool, guard i (fun j => if j = q then b else false) = true)
    (hu : ∀ j, j ≠ i → j ≠ q → ∀ x, guard j x = true) :
    H φ guard f = 0 ↔ ∃ c : Bool → ℂ, ∀ x, f x = c (x q) * sign (φ x) :=
  (kernel_energy φ guard f hs).trans (slice_energy_iff φ guard f hs i q hne hq h hu)

theorem H_linear (a b : ℂ) (f g : Ket I) :
    H φ guard (a • f + b • g) = a • H φ guard f + b • H φ guard g := by
  funext x
  simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [P, G, S, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split <;> ring

theorem signed_mass (c : ℂ) :
    mass (fun x => c * sign (φ x)) = 2 ^ Fintype.card I * Complex.normSq c := by
  have e (b : Bool) : Complex.normSq (sign b) = 1 := by cases b <;> simp [sign]
  simp [mass, e, Cube]

theorem normalized_ground (hs : Stable guard) (hc : Connected guard) :
    ∃ f : Ket I, H φ guard f = 0 ∧ mass f = 1 := by
  let d : ℝ := 2 ^ Fintype.card I
  let c : ℂ := (↑(√d) : ℂ)⁻¹
  refine ⟨fun x => c * sign (φ x), (kernel_iff φ guard _ hs hc).mpr ⟨c, fun _ => rfl⟩, ?_⟩
  have hd : 0 < d := by unfold d; positivity
  rw [signed_mass, Complex.normSq_inv, Complex.normSq_ofReal, ← pow_two,
    Real.sq_sqrt hd.le, mul_inv_cancel₀ hd.ne']

end ClockNetwork.StillGround
