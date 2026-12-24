import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Real
open scoped RealInnerProductSpace MatrixOrder ComplexOrder

/-!
# Calibrated Gram matrices on three and four arcs (Sections 9–11)

The reduction to these finite matrices is a hypothesis. Product labels include
mismatched link ends. The extra index `none` is the normalized central sector,
never a product label and never an index of a partial transpose.
-/
noncomputable section
namespace ClockReadout

def chord (t : ℝ) := √(2 - 2 * t)
def arc (t : ℝ) := min (arccos t) (π / 2)

def Triangle (f : ℝ → ℝ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y z : E),
    ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → f ⟪x,z⟫ ≤ f ⟪x,y⟫ + f ⟪y,z⟫

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma chord_eq (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    chord ⟪x,y⟫ = ‖x - y‖ := by
  unfold chord
  rw [show 2 - 2 * ⟪x,y⟫ = ‖x - y‖ ^ 2 by rw [norm_sub_sq_real, hx, hy]; ring,
    sqrt_sq (norm_nonneg _)]

lemma chord_triangle : Triangle chord := by
  intro V _ _ x y z hx hy hz
  rw [chord_eq x z hx hz, chord_eq x y hx hy, chord_eq y z hy hz]
  simpa only [dist_eq_norm] using dist_triangle x y z

lemma perpendicular (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - ⟪x,y⟫ • y‖ = sin (arccos ⟪x,y⟫) := by
  rw [sin_arccos, ← sqrt_sq (norm_nonneg (x - _)), norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hx, hy]
  ring_nf

lemma angle_triangle (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    arccos ⟪x,z⟫ ≤ arccos ⟪x,y⟫ + arccos ⟪y,z⟫ := by
  by_cases h : arccos ⟪x,y⟫ + arccos ⟪y,z⟫ ≤ π
  · have bound := (abs_le.mp (abs_real_inner_le_norm
      (x - ⟪x,y⟫ • y) (z - ⟪z,y⟫ • y))).1
    rw [perpendicular x y hx hy, perpendicular z y hz hy, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hy, real_inner_comm y z] at bound
    have hxy := abs_le.mp (abs_real_inner_le_norm x y)
    have hyz := abs_le.mp (abs_real_inner_le_norm y z)
    rw [hx, hy, one_mul] at hxy
    rw [hy, hz, one_mul] at hyz
    have c : cos (arccos ⟪x,y⟫ + arccos ⟪y,z⟫) ≤ ⟪x,z⟫ := by
      rw [cos_add, cos_arccos hxy.1 hxy.2, cos_arccos hyz.1 hyz.2]
      linarith
    exact (arccos_le_arccos c).trans_eq
      (arccos_cos (add_nonneg (arccos_nonneg _) (arccos_nonneg _)) h)
  · exact (arccos_le_pi _).trans (le_of_not_ge h)

lemma arc_triangle : Triangle arc := by
  intro V _ _ x y z hx hy hz
  unfold arc
  have h := angle_triangle x y z hx hy hz
  have h₁ := arccos_nonneg ⟪x,y⟫
  have h₂ := arccos_nonneg ⟪y,z⟫
  simp only [min_def]
  split_ifs <;> linarith [pi_pos]

/-- A positive unit-diagonal complex matrix gives real unit vectors. -/
lemma gram {I : Type} [Fintype I] (H : Matrix I I ℂ)
    (pos : H.PosSemidef) (unit : ∀ i, H i i = 1) :
    ∃ v : I → EuclideanSpace ℂ I, (∀ i, ‖v i‖ = 1) ∧
      ∀ i j, ⟪v i, v j⟫ = (H i j).re := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.nonneg
  let v : I → EuclideanSpace ℂ I := fun i => WithLp.toLp 2 (fun k => B k i)
  have he (i j : I) : ⟪v i, v j⟫ = (H i j).re := by
    rw [PiLp.inner_apply, hB, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    change ⟪B k i, B k j⟫ = (star (B k i) * B k j).re
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm]
    rfl
  refine ⟨v, fun i => ?_, he⟩
  have e := he i i
  rw [real_inner_self_eq_norm_sq, unit, Complex.one_re] at e
  nlinarith [norm_nonneg (v i)]

lemma gram_triangle {I : Type} [Fintype I] {f : ℝ → ℝ} (hf : Triangle f)
    {H : Matrix I I ℂ} (psd : H.PosSemidef) (hu : ∀ i, H i i = 1) (x y z : I) :
    f (H x z).re ≤ f (H x y).re + f (H y z).re := by
  obtain ⟨v, hv, he⟩ := gram H psd hu
  simp only [← he]
  exact hf _ _ _ (hv x) (hv y) (hv z)

structure Frame (W : Type) [Fintype W] where
  H : Matrix (Option W) (Option W) ℂ
  pos : H.PosSemidef
  unit : ∀ i, H i i = 1

namespace Frame
variable {W : Type} [Fintype W] (F : Frame W) (f : ℝ → ℝ)

def d (x y : W) := f (F.H (some x) (some y)).re
def central (x : W) := f (F.H none (some x)).re

lemma symm (x y : W) : F.d f x y = F.d f y x := by
  unfold d
  rw [← F.pos.1.apply (some x) (some y)]
  rfl

lemma via (hf : Triangle f) (x y z : W) : F.d f x z ≤ F.d f x y + F.d f y z :=
  gram_triangle hf F.pos F.unit (some x) (some y) (some z)

lemma via_center (hf : Triangle f) (x z : W) :
    F.d f x z ≤ F.central f x + F.central f z := by
  have h := gram_triangle hf F.pos F.unit (some x) none (some z)
  rw [← F.pos.1.apply (some x) none] at h
  exact h

/-- Swap the indicated digits between the matrix indices. The center is excluded. -/
def partialGram (s : W → W → W) : Matrix W W ℂ :=
  Matrix.of fun x y => F.H (some (s x y)) (some (s y x))

lemma segment (hf : Triangle f) {s : W → W → W} (hs : (F.partialGram s).PosSemidef)
    (x y z : W) :
    F.d f (s x z) (s z x) ≤ F.d f (s x y) (s y x) + F.d f (s y z) (s z y) :=
  gram_triangle hf hs (fun i => F.unit (some (s i i))) x y z

end Frame

abbrev Word3 := Fin 4 × Fin 4 × Fin 4
abbrev Word4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

def swap2 (x y : Word3) : Word3 := (x.1, y.2.1, x.2.2)
def swap3 (x y : Word3) : Word3 := (x.1, x.2.1, y.2.2)
def swap23 (x y : Word4) : Word4 := (x.1, y.2.1, y.2.2.1, x.2.2.2)
def swapSecond (x y : Word4) : Word4 := (x.1, y.2.1, x.2.2)
def swapLast (x y : Word4) : Word4 := (x.1, x.2.1, x.2.2.1, y.2.2.2)

/-- Only the transposes actually used on three arcs are needed. -/
structure Three (F : Frame Word3) : Prop where
  orth : (F.H (some (0,0,0)) (some (3,3,3))).re = 0
  p2 : (F.partialGram swap2).PosSemidef
  p3 : (F.partialGram swap3).PosSemidef

/-- The five segments are common to the chord and angle proofs. -/
lemma five_segments {F : Frame Word3} (p : Three F) {f : ℝ → ℝ} (hf : Triangle f) :
    f 0 ≤ F.d f (0,1,2) (1,2,0) + F.d f (1,2,0) (1,3,2) +
      F.d f (1,2,0) (2,1,3) + F.d f (2,0,1) (2,1,3) + F.d f (2,1,3) (3,2,1) := by
  let d := F.d f
  have h₁ : d (0,0,0) (3,3,3) ≤ d (0,1,0) (1,3,0) + d (1,0,0) (3,1,3) :=
    F.segment f hf p.p2 (0,3,0) (1,1,0) (3,0,3)
  have h₂ : d (1,0,0) (3,1,3) ≤ d (1,2,0) (2,1,3) + d (2,0,3) (3,2,3) :=
    F.segment f hf p.p2 (1,1,0) (2,2,3) (3,0,3)
  have h₃ : d (0,1,0) (1,3,0) ≤ d (0,1,2) (1,2,0) + d (1,2,0) (1,3,2) :=
    F.segment f hf p.p3 (0,1,0) (1,2,2) (1,3,0)
  have h₄ : d (2,0,3) (3,2,3) ≤ d (2,0,1) (2,1,3) + d (2,1,3) (3,2,1) :=
    F.segment f hf p.p3 (2,0,3) (2,1,1) (3,2,3)
  rw [show f 0 = F.d f (0,0,0) (3,3,3) by rw [Frame.d, p.orth]]
  dsimp only [d] at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

/-- Hypotheses list individual calibrated flips, never a multi-leg route. -/
def Shared (b : ℝ) : Prop :=
  ∃ F : Frame Word3, Three F ∧
    F.central chord (0,1,2) ≤ b ∧ F.central chord (1,2,0) ≤ b ∧
    F.central chord (2,1,3) ≤ b ∧ F.central chord (3,2,1) ≤ b ∧
    F.d chord (1,2,0) (1,3,2) ≤ b ∧ F.d chord (2,0,1) (2,1,3) ≤ b

lemma shared_bound {b : ℝ} (h : Shared b) : √2 ≤ 8 * b := by
  obtain ⟨F, p, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have path := five_segments p chord_triangle
  rw [show chord 0 = √2 by simp [chord]] at path
  linarith only [path, h₁, h₂, h₃, h₄, h₅, h₆,
    F.via_center chord chord_triangle (0,1,2) (1,2,0),
    F.via_center chord chord_triangle (1,2,0) (2,1,3),
    F.via_center chord chord_triangle (2,1,3) (3,2,1)]

def Alternating (b : ℝ) : Prop :=
  ∃ F : Frame Word4, (F.H (some (0,0,0,0)) (some (3,3,3,3))).re = 0 ∧
    (F.partialGram swap23).PosSemidef ∧ (F.partialGram swapLast).PosSemidef ∧
    (F.partialGram swapSecond).PosSemidef ∧
    F.d chord (0,0,1,2) (1,3,3,2) ≤ b ∧ F.d chord (1,2,0,0) (1,3,3,2) ≤ b ∧
    F.d chord (0,0,1,2) (3,2,1,3) ≤ b

lemma alternating_bound {b : ℝ} (h : Alternating b) : √2 ≤ 6 * b := by
  obtain ⟨F, orth, p23, p4, p2, a, c, e⟩ := h
  let d := F.d chord
  have h₁ : d (0,0,0,0) (3,3,3,3) ≤ d (0,0,1,0) (1,3,3,0) + d (1,0,0,0) (3,0,1,3) :=
    F.segment chord chord_triangle p23 (0,3,3,0) (1,0,1,0) (3,0,0,3)
  have h₂ : d (0,0,1,0) (1,3,3,0) ≤ d (0,0,1,2) (1,2,0,0) + d (1,2,0,0) (1,3,3,2) :=
    F.segment chord chord_triangle p4 (0,0,1,0) (1,2,0,2) (1,3,3,0)
  have h₃ : d (1,0,0,0) (3,0,1,3) ≤ d (1,2,0,0) (0,0,1,2) + d (0,0,1,2) (3,2,1,3) :=
    F.segment chord chord_triangle p2 (1,0,0,0) (0,2,1,2) (3,0,1,3)
  dsimp only [d] at h₁ h₂ h₃
  rw [show F.d chord (0,0,0,0) (3,3,3,3) = √2 by simp [Frame.d, orth, chord]] at h₁
  linarith only [h₁, h₂, h₃, a, c, e,
    F.via chord chord_triangle (0,0,1,2) (1,3,3,2) (1,2,0,0),
    F.symm chord (1,3,3,2) (1,2,0,0), F.symm chord (1,2,0,0) (0,0,1,2)]

def Nonalternating (b : ℝ) : Prop :=
  ∃ F : Frame Word4, (F.H (some (0,0,0,0)) (some (3,3,3,3))).re = 0 ∧
    (F.partialGram swap23).PosSemidef ∧
    F.d chord (0,1,2,0) (2,1,2,1) ≤ b ∧ F.d chord (2,0,0,1) (2,1,2,1) ≤ b ∧
    F.d chord (3,2,1,3) (1,2,1,2) ≤ b ∧ F.d chord (1,3,3,2) (1,2,1,2) ≤ b ∧
    F.central chord (0,1,2,0) ≤ b ∧ F.central chord (3,2,1,3) ≤ b

lemma nonalternating_bound {b : ℝ} (h : Nonalternating b) : √2 ≤ 8 * b := by
  obtain ⟨F, orth, p, a, c, e, g, i, j⟩ := h
  let d := F.d chord
  have h₁ : d (0,0,0,0) (2,1,2,1) ≤ d (0,1,2,0) (2,1,2,1) + d (2,0,0,1) (2,1,2,1) :=
    F.segment chord chord_triangle p (0,1,2,0) (2,1,2,1) (2,0,0,1)
  have h₂ : d (3,3,3,3) (1,2,1,2) ≤ d (3,2,1,3) (1,2,1,2) + d (1,3,3,2) (1,2,1,2) :=
    F.segment chord chord_triangle p (3,2,1,3) (1,2,1,2) (1,3,3,2)
  dsimp only [d] at h₁ h₂
  have start : F.d chord (0,0,0,0) (3,3,3,3) = √2 := by simp [Frame.d, orth, chord]
  linarith only [h₁, h₂, a, c, e, g, i, j, start,
    F.via chord chord_triangle (0,0,0,0) (2,1,2,1) (3,3,3,3),
    F.via chord chord_triangle (2,1,2,1) (0,1,2,0) (3,3,3,3),
    F.via chord chord_triangle (0,1,2,0) (3,2,1,3) (3,3,3,3),
    F.via chord chord_triangle (3,2,1,3) (1,2,1,2) (3,3,3,3),
    F.via_center chord chord_triangle (0,1,2,0) (3,2,1,3),
    F.symm chord (2,1,2,1) (0,1,2,0), F.symm chord (1,2,1,2) (3,3,3,3)]

/-- Theorem 5 from the reduced face data. Section 9 supplies the individual
flip bounds with b = Dq, where q is obtained from (3). -/
theorem two_pair_obstruction {p D δg δh : ℝ} (hp : 0 < p) (hD : 0 < D)
    (loss : 0 ≤ δg + δh)
    (face : let b := D * √(2 * (δg + δh) / p)
            Shared b ∨ Alternating b ∨ Nonalternating b) :
    p / (64 * D ^ 2) ≤ δg + δh := by
  let b := D * √(2 * (δg + δh) / p)
  have hb : 0 ≤ b := by unfold b; positivity
  have h : √2 ≤ 8 * b := by
    rcases face with h | h | h
    · exact shared_bound h
    · exact (alternating_bound h).trans (by linarith)
    · exact nonalternating_bound h
  have hs := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  unfold b at hs
  rw [sq_sqrt (by norm_num), mul_pow, mul_pow, sq_sqrt (by positivity)] at hs
  apply (div_le_iff₀ (by positivity : 0 < 64 * D ^ 2)).mpr
  field_simp at hs
  linarith

/-- The twelve normalized real overlaps, before truncation. Diagonal outer
entries are unused. A different matrix may witness each ordering. -/
abbrev Corr := Set.Icc (-1 : ℝ) 1
abbrev Site := Fin 3

structure Overlaps where
  η : Site → Corr
  ζ : Site → Corr
  ξ : Site → Site → Corr

namespace Overlaps
variable (C : Overlaps)

def centralMean (f : ℝ → ℝ) :=
  (f (C.η 0) + f (C.η 1) + f (C.η 2) + f (C.ζ 0) + f (C.ζ 1) + f (C.ζ 2)) / 6

def outerMean (f : ℝ → ℝ) :=
  (f (C.ξ 0 1) + f (C.ξ 1 0) + f (C.ξ 0 2) + f (C.ξ 2 0) +
    f (C.ξ 1 2) + f (C.ξ 2 1)) / 6

/-- In order (i,j,k), only j and k are calibrated. The digits for the
singletons are 201, 120, 012. Their complements are 132, 213, 321. -/
def Calibrated : Prop :=
  ∀ i j k : Site, i ≠ j → i ≠ k → j ≠ k → ∃ F : Frame Word3, Three F ∧
    F.central id (0,1,2) = C.η k ∧ F.central id (1,2,0) = C.η j ∧
    F.central id (2,1,3) = C.ζ j ∧ F.central id (3,2,1) = C.ζ k ∧
    F.d id (1,2,0) (1,3,2) = C.ξ j i ∧ F.d id (2,0,1) (2,1,3) = C.ξ i j ∧
    F.d id (0,1,2) (1,3,2) = C.ξ k i ∧ F.d id (2,0,1) (3,2,1) = C.ξ i k

lemma routes (h : C.Calibrated) (i j k : Site) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    π / 2 ≤ arc (C.η k) + 2 * arc (C.η j) + 2 * arc (C.ζ j) + arc (C.ζ k) +
      arc (C.ξ j i) + arc (C.ξ i j) ∧
    π / 2 ≤ arc (C.η j) + arc (C.ζ j) + arc (C.ξ k i) + 2 * arc (C.ξ j i) +
      2 * arc (C.ξ i j) + arc (C.ξ i k) := by
  obtain ⟨F, p, a, b, c, d, e, f, g, l⟩ := h i j k hij hik hjk
  have path := five_segments p arc_triangle
  rw [show arc 0 = π / 2 by simp [arc]] at path
  rw [← a, ← b, ← c, ← d, ← e, ← f, ← g, ← l]
  change π / 2 ≤ F.central arc (0,1,2) + 2 * F.central arc (1,2,0) +
      2 * F.central arc (2,1,3) + F.central arc (3,2,1) +
      F.d arc (1,2,0) (1,3,2) + F.d arc (2,0,1) (2,1,3) ∧
    π / 2 ≤ F.central arc (1,2,0) + F.central arc (2,1,3) +
      F.d arc (0,1,2) (1,3,2) + 2 * F.d arc (1,2,0) (1,3,2) +
      2 * F.d arc (2,0,1) (2,1,3) + F.d arc (2,0,1) (3,2,1)
  have middle := F.via_center arc arc_triangle (1,2,0) (2,1,3)
  constructor
  · linarith only [path, middle, F.via_center arc arc_triangle (0,1,2) (1,2,0),
      F.via_center arc arc_triangle (2,1,3) (3,2,1)]
  · linarith only [path, middle, F.via arc arc_triangle (0,1,2) (1,3,2) (1,2,0),
      F.via arc arc_triangle (2,1,3) (2,0,1) (3,2,1), F.symm arc (1,3,2) (1,2,0),
      F.symm arc (2,1,3) (2,0,1)]

lemma average_routes (h : C.Calibrated) :
    π / 2 ≤ 6 * C.centralMean arc + 2 * C.outerMean arc ∧
    π / 2 ≤ 2 * C.centralMean arc + 6 * C.outerMean arc := by
  have a := C.routes h 0 1 2 (by decide) (by decide) (by decide)
  have b := C.routes h 0 2 1 (by decide) (by decide) (by decide)
  have c := C.routes h 1 0 2 (by decide) (by decide) (by decide)
  have d := C.routes h 1 2 0 (by decide) (by decide) (by decide)
  have e := C.routes h 2 0 1 (by decide) (by decide) (by decide)
  have f := C.routes h 2 1 0 (by decide) (by decide) (by decide)
  unfold centralMean outerMean
  constructor
  · linarith only [a.1, b.1, c.1, d.1, e.1, f.1]
  · linarith only [a.2, b.2, c.2, d.2, e.2, f.2]

end Overlaps

lemma arc_mem (x : ℝ) : arc x ∈ Set.Icc (0 : ℝ) (π / 2) :=
  ⟨le_min (arccos_nonneg _) (by positivity), min_le_right _ _⟩

lemma truncation (x : Corr) : (x : ℝ) ≤ cos (arc x) := by
  unfold arc
  rcases le_total (arccos x) (π / 2) with h | h
  · rw [min_eq_left h, cos_arccos x.property.1 x.property.2]
  · rw [min_eq_right h, cos_pi_div_two]
    exact le_of_not_gt (fun hx => h.not_gt (arccos_lt_pi_div_two.mpr hx))

lemma supporting_line {x r : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (π / 2))
    (hr : r ∈ Set.Icc (0 : ℝ) (π / 2)) :
    cos x ≤ cos r - sin r * (x - r) := by
  have c := strictConcaveOn_cos_Icc.concaveOn
  have a : x ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith [hx.1, pi_pos], hx.2⟩
  have b : r ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith [hr.1, pi_pos], hr.2⟩
  rcases lt_trichotomy x r with h | h | h
  · have s := c.le_slope_of_hasDerivAt a b h (hasDerivAt_cos r)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at s
    linarith
  · simp [h]
  · have s := c.slope_le_of_hasDerivAt b a h (hasDerivAt_cos r)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at s
    linarith

/-- Jensen for the six equally weighted entries of either kind, including
the initial truncation. Sum the supporting lines at the mean angle. -/
lemma jensen_six (a b c d e f : Corr) :
    let m := (arc a + arc b + arc c + arc d + arc e + arc f) / 6
    m ∈ Set.Icc (0 : ℝ) (π / 2) ∧
      ((a : ℝ) + b + c + d + e + f) / 6 ≤ cos m := by
  intro m
  have hm : m ∈ Set.Icc (0 : ℝ) (π / 2) := by
    unfold m
    constructor
    · linarith only [(arc_mem a).1, (arc_mem b).1, (arc_mem c).1,
        (arc_mem d).1, (arc_mem e).1, (arc_mem f).1]
    · linarith only [(arc_mem a).2, (arc_mem b).2, (arc_mem c).2,
        (arc_mem d).2, (arc_mem e).2, (arc_mem f).2]
  have step (x : Corr) := (truncation x).trans (supporting_line (arc_mem x) hm)
  refine ⟨hm, ?_⟩
  linear_combination (step a + step b + step c + step d + step e + step f) / 6

lemma weighted_angle {a b : ℝ} (h : π / 2 ≤ 6 * a + 2 * b)
    (k : π / 2 ≤ 2 * a + 6 * b) : 0 ≤ √2 * (a - π / 16) + (b - π / 16) := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := sqrt_nonneg 2
  have hx : 0 ≤ 3 * √2 - 1 := by nlinarith
  have hy : 0 ≤ 3 - √2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h hx, mul_le_mul_of_nonneg_left k hy]

/-- The balanced input has six central weights √2/8 and six outer weights
1/8. Dividing their weighted sum by three gives this mean score. -/
def meanScore (C : Overlaps) := (√2 * C.centralMean id + C.outerMean id) / 4

theorem balanced_triangle (C : Overlaps) (h : C.Calibrated) :
    meanScore C ≤ (1 + √2) / 4 * cos (π / 16) := by
  obtain ⟨h₁, h₂⟩ := C.average_routes h
  have ha : C.centralMean arc ∈ Set.Icc (0 : ℝ) (π / 2) ∧
      C.centralMean id ≤ cos (C.centralMean arc) :=
    jensen_six (C.η 0) (C.η 1) (C.η 2) (C.ζ 0) (C.ζ 1) (C.ζ 2)
  have hb : C.outerMean arc ∈ Set.Icc (0 : ℝ) (π / 2) ∧
      C.outerMean id ≤ cos (C.outerMean arc) :=
    jensen_six (C.ξ 0 1) (C.ξ 1 0) (C.ξ 0 2) (C.ξ 2 0) (C.ξ 1 2) (C.ξ 2 1)
  have hr : π / 16 ∈ Set.Icc (0 : ℝ) (π / 2) :=
    ⟨by positivity, by linarith [pi_pos]⟩
  have hs := sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [pi_pos])
  unfold meanScore
  linarith only [mul_le_mul_of_nonneg_left (ha.2.trans (supporting_line ha.1 hr)) (sqrt_nonneg 2),
    hb.2.trans (supporting_line hb.1 hr), mul_nonneg hs (weighted_angle h₁ h₂)]

end ClockReadout
