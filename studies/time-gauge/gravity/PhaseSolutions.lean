import Cosmological
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Solving the deformed constraints by a phase

Work directly with complex functions and real directional derivatives.
Membership in the polynomial test domain is not required of a solution.
Any globally calibrated clock removes the signed cosmological term on
its sector. A nonzero coefficient detects a topological obstruction
even if no polynomial assumption is made on the wave functional.
-/
noncomputable section
open FieldTest

namespace Electric.Chart.Integral
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart (Fin 3) R}

def lineEq (P : C.Gen) (e : C.Triad) (w : ℝ) (p : C.Triad → ℂ) : Prop :=
  HasDerivAt (fun t : ℝ => p (e + t • P.ev e)) (-Complex.I * w * p e) 0

def solves (L : C.Integral) (s : Set C.Triad) (k : ℝ) (p : C.Triad → ℂ) : Prop :=
  ∀ e ∈ s, (∀ f, lineEq (C.normal f) e (k * L.rate f e) p) ∧
    ∀ X, lineEq (C.spatial X) e 0 p

theorem lineEq_wave (P : C.Gen) (e : C.Triad) (w : ℝ) (p : Wave C.Triad) :
    lineEq P e w p.val ↔ (momentum P p).val e + w * p.val e = 0 := by
  have h : HasDerivAt (fun t : ℝ => p.val (e + t • P.ev e)) ((act P p).val e) 0 :=
    (has_direction P p e).hasDerivAt
  change _ ↔ -Complex.I * (act P p).val e + w * p.val e = 0
  constructor
  · intro he
    rw [h.unique he]
    linear_combination (w * p.val e) * Complex.I_sq
  · intro he
    have hd : (act P p).val e = -Complex.I * w * p.val e := by
      linear_combination Complex.I * he + (act P p).val e * Complex.I_sq
    rwa [hd] at h

theorem wave_iff (L : C.Integral) (s : Set C.Triad) (k : ℝ) (p : Wave C.Triad) :
    L.solves s k p.val ↔ ∀ e ∈ s, (∀ f, (L.H k f p).val e = 0) ∧
    ∀ X, (momentum (C.spatial X) p).val e = 0 := by
  simp only [solves, lineEq_wave, Complex.ofReal_mul, mul_assoc, Complex.ofReal_zero,
    zero_mul, add_zero, H, withTerm_apply, potential_ev]

def phase (k t : ℝ) : ℂ := Complex.exp (-Complex.I * (k : ℂ) * t)

theorem phase_unit (k t : ℝ) : ‖phase k t‖ = 1 := by
  rw [phase, show -Complex.I * (k : ℂ) * t = ((-k*t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_mul (k j t : ℝ) : phase k t * phase j t = phase (k+j) t := by
  rw [phase, phase, phase, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

theorem line_phase {P : C.Gen} {e : C.Triad} {T : C.Triad → ℝ} {r w : ℝ}
    (k : ℝ) (ht : HasDerivAt (fun t : ℝ => T (e + t • P.ev e)) r 0)
    {p : C.Triad → ℂ} (hp : lineEq P e w p) :
    lineEq P e (k*r+w) (fun x => phase k (T x) * p x) := by
  unfold lineEq at *
  have h := (ht.ofReal_comp.const_mul (-Complex.I * (k : ℂ))).cexp.mul hp
  simp only [zero_smul, add_zero] at h
  unfold phase
  convert h using 1
  push_cast
  ring


variable {s : Set C.Triad} {L : C.Integral} {T : C.Triad → ℝ}
  {p : C.Triad → ℂ} {j : ℝ}

theorem shift_solution (clock : L.VolumeClock s T) (k : ℝ) (hp : L.solves s j p) :
    L.solves s (k+j) (fun x => phase k (T x) * p x) := by
  intro e he
  constructor
  · intro f
    rw [add_mul]
    exact line_phase k ((clock e he).1 f) ((hp e he).1 f)
  · intro X
    simpa only [mul_zero, add_zero] using
      line_phase k ((clock e he).2 X) ((hp e he).2 X)

/-- Both directions on the differentiable solution space, without a
choice of inner product. -/
theorem phase_equivalence (clock : L.VolumeClock s T) (k j : ℝ) (p : C.Triad → ℂ) :
    L.solves s (k+j) (fun x => phase k (T x) * p x) ↔ L.solves s j p := by
  refine ⟨fun h => ?_, shift_solution clock k⟩
  have h' := shift_solution clock (-k) h
  simp only [neg_add_cancel_left, ← mul_assoc, phase_mul, neg_add_cancel] at h'
  simpa [phase] using h'

theorem profile {a : Expr C.Triad ℝ}
    (fixed : ∀ e ∈ s, (∀ f, ((C.normal f).along a).ev e = 0) ∧
      ∀ X, ((C.spatial X).along a).ev e = 0)
    (p : ℝ → ℂ) (hp : Differentiable ℝ p) : L.solves s 0 (fun e => p (a.ev e)) := by
  intro e he
  have h (P : C.Gen) (hz : (P.along a).ev e = 0) :
      lineEq P e 0 (fun x => p (a.ev x)) := by
    have hd := (hp (a.ev e)).hasDerivAt.scomp_of_eq 0 (real_line P a e) (by simp)
    simpa [lineEq, hz, Function.comp_def] using hd
  constructor
  · intro f
    rw [zero_mul]
    exact h _ ((fixed e he).1 f)
  · exact fun X => h _ ((fixed e he).2 X)

theorem phase_only (clock : L.VolumeClock s T) (k : ℝ) :
    L.solves s k (fun x => phase k (T x)) := by
  have one : L.solves s 0 (fun _ => 1) := by
    intro e _
    constructor <;> intro v <;> simp [lineEq] <;> exact hasDerivAt_const _ _
  simpa using shift_solution clock k one

#print axioms wave_iff
#print axioms phase_unit
#print axioms phase_equivalence
#print axioms profile
end Electric.Chart.Integral

namespace TorusSpace
open Electric.Chart.Integral
set_option synthInstance.maxHeartbeats 120000

/-- A single fixed point detects the cosmological term. Vanishing
there does not imply the vanishing of the solution everywhere. -/
theorem ground_node {B : Periods} {s : Set chart.Triad}
    {k : ℝ} {p : chart.Triad → ℂ} (hk : k ≠ 0) (hB : B.det ≠ 0)
    (he : ground B ∈ s) (hp : integral.solves s k p) : p (ground B) = 0 := by
  have h := (hp _ he).1 1
  unfold lineEq at h
  simp only [ground_frozen, smul_zero, add_zero, ground_rate] at h
  have heq := h.unique (hasDerivAt_const (0:ℝ) (p (ground B)))
  exact (mul_eq_zero.mp heq).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero hk hB)))

theorem nonvanishing_iff (B : Periods) (k : ℝ) (hk : k ≠ 0) :
    (∃ p : chart.Triad → ℂ, integral.solves (sector B) k p ∧
      ∀ e ∈ sector B, regular e → p e ≠ 0) ↔ B.det = 0 := by
  constructor
  · rintro ⟨p,hp,hn⟩
    by_contra hB
    exact hn _ (ground_mem B) (regular_ground hB) (ground_node hk hB (ground_mem B) hp)
  · intro hB
    obtain ⟨T,hT⟩ := (sector_iff B).mpr hB
    exact ⟨_, phase_only hT k, fun _ _ _ => Complex.exp_ne_zero _⟩

theorem regular_phase_iff (B : Periods) (k : ℝ) (hk : k ≠ 0) :
    (∃ p, integral.solves {e | periods e = B ∧ regular e} k p ∧
      ∀ e, periods e = B → regular e → ‖p e‖ = 1) ↔ B.det = 0 := by
  constructor
  · rintro ⟨p,hp,hn⟩
    by_contra hB
    have he := (mem_sector _ _).mp (ground_mem B)
    have hu := hn _ he (regular_ground hB)
    have hg : ground B ∈ {e | periods e = B ∧ regular e} := ⟨he,regular_ground hB⟩
    rw [ground_node hk hB hg hp, norm_zero] at hu
    exact zero_ne_one hu
  · intro hB
    obtain ⟨T,hT⟩ := (regular_criterion B).mpr hB
    exact ⟨_, phase_only hT k, fun _ _ _ => phase_unit _ _⟩

#print axioms ground_node
#print axioms nonvanishing_iff
#print axioms regular_phase_iff
end TorusSpace
