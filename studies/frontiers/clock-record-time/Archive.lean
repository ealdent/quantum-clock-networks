import Frontiers.clock_record_time.Clock
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-!
Two readers in the sign basis of the second qubit. In block false the
question is X for both settings. In block true it is Y for A and X for G.
The archive consists of arbitrary positive four-by-four matrices adding to
the maximally mixed state. Its labels can be arbitrary functions of the hidden
index, independently for A and G. No block diagonality is assumed.
-/
namespace ReaderArchive
open Matrix
open scoped ComplexOrder BigOperators
noncomputable section

abbrev Label := Bool × Fin 2
abbrev M := Matrix Label Label ℂ
def mass (ρ : M) (b : Bool) : ℝ := (ρ (b,0) (b,0)).re + (ρ (b,1) (b,1)).re
def z (ρ : M) (b : Bool) : ℂ := ρ (b,1) (b,0)
def bias (ρ : M) (y b : Bool) : ℝ :=
  if y then 2 * (z ρ b).im else 2 * (z ρ b).re

theorem mass_nonneg {ρ : M} (h : ρ.PosSemidef) (b : Bool) : 0 ≤ mass ρ b := by
  have u := (Complex.nonneg_iff.mp (h.submatrix (fun i : Fin 2 => (b,i))).trace_nonneg).1
  simpa [mass, trace, diag, Fin.sum_univ_two] using u

/-- Every two-dimensional principal submatrix has nonnegative determinant.
This also covers blocks of zero mass, without conditioning on them. -/
theorem disk {ρ : M} (h : ρ.PosSemidef) (b : Bool) :
    bias ρ true b ^ 2 + bias ρ false b ^ 2 ≤ mass ρ b ^ 2 := by
  have det := (Complex.nonneg_iff.mp (h.submatrix (fun i : Fin 2 => (b,i))).det_nonneg).1
  rw [det_fin_two] at det
  simp only [submatrix_apply] at det
  have cross : ρ (b,0) (b,1) = star (ρ (b,1) (b,0)) :=
    (h.isHermitian.apply _ _).symm
  have diagReal (i : Label) : (ρ i i).im = 0 := by
    have e := congrArg Complex.im (h.isHermitian.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at e
    linarith
  rw [cross] at det
  simp only [Complex.star_def, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    diagReal] at det
  simp [bias, z, mass]
  nlinarith [sq_nonneg ((ρ (b,0) (b,0)).re - (ρ (b,1) (b,1)).re)]

def sign (s : Fin 2) : ℝ := if s = 0 then 1 else -1
def angle (y : Bool) (s : Fin 2) : ℂ :=
  (sign s : ℂ) * if y then Complex.I else 1

def ket (a : Bool) (l i : Label) : ℂ :=
  if i.1 = l.1 then (if i.2 = 0 then 1 else angle (a && l.1) l.2) else 0

def projector (a : Bool) (l : Label) : M :=
  (1 / 2 : ℂ) • vecMulVec (ket a l) (star (ket a l))

def reward (ρ : M) (a : Bool) (l : Label) : ℝ :=
  (projector a l * ρ).trace.re

theorem projector_pos (a : Bool) (l : Label) : (projector a l).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (show (0:ℂ) ≤ 1/2 by rw [Complex.nonneg_iff]; norm_num)

/-- The archive score is the Born probability for the reported target.
Each reported label selects exactly one of the two principal submatrices. -/
theorem reward_identity {ρ : M} (h : ρ.PosSemidef) (a b : Bool) (s : Fin 2) :
    reward ρ a (b,s) = (mass ρ b + sign s * bias ρ (a && b) b) / 2 := by
  have cross : ρ (b,0) (b,1) = star (ρ (b,1) (b,0)) :=
    (h.isHermitian.apply _ _).symm
  cases b <;> cases a <;> fin_cases s <;>
    simp [reward, projector, trace, diag, mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, vecMulVec, ket, angle, sign, mass, bias, z, cross,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem bias_le {ρ : M} (h : ρ.PosSemidef) (y b : Bool) :
    |bias ρ y b| ≤ mass ρ b := by
  have hd := disk h b
  have hm := mass_nonneg h b
  rw [abs_le]
  cases y <;> constructor <;> nlinarith [sq_nonneg (bias ρ true b), sq_nonneg (bias ρ false b)]

theorem sign_le (s : Fin 2) (x : ℝ) : sign s * x ≤ |x| := by
  unfold sign
  split
  · simpa using le_abs_self x
  · simpa using neg_le_abs x

theorem reward_le {ρ : M} (h : ρ.PosSemidef) (a : Bool) (l : Label) :
    reward ρ a l ≤ mass ρ false + (mass ρ true + |bias ρ a true|) / 2 := by
  rcases l with ⟨_|_,s⟩
  · rw [reward_identity h]
    have u := (sign_le s _).trans (bias_le h (a && false) false)
    linarith [mass_nonneg h true, abs_nonneg (bias ρ a true)]
  · rw [reward_identity h, Bool.and_true]
    linarith [sign_le s (bias ρ a true), mass_nonneg h false]

variable {Λ : Type*} [Fintype Λ]

structure Archive (ρ : Λ → M) : Prop where
  positive : ∀ i, (ρ i).PosSemidef
  total : ∑ i, ρ i = (1/4 : ℂ) • (1 : M)

def score (ρ : Λ → M) (a : Bool) (f : Λ → Label) : ℝ :=
  ∑ i, reward (ρ i) a (f i)

theorem block_total {ρ : Λ → M} (h : Archive ρ) (b : Bool) :
    ∑ i, mass (ρ i) b = 1/2 := by
  have d (s : Fin 2) := congrArg (fun t : M => (t (b,s) (b,s)).re) h.total
  simp only [Matrix.sum_apply, Complex.re_sum, smul_apply, one_apply_eq, smul_eq_mul, mul_one] at d
  simp only [mass, Finset.sum_add_distrib, d]
  norm_num

theorem disk_sum {ρ : Λ → M} (h : Archive ρ) (s : Finset Λ) :
    (∑ i ∈ s, |bias (ρ i) true true|)^2 + (∑ i ∈ s, |bias (ρ i) false true|)^2 ≤
    (∑ i ∈ s, mass (ρ i) true)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    apply ClockRead.add_disk _ _ _ _ _ _ (mass_nonneg (h.positive i) _)
      (Finset.sum_nonneg (fun j _ => mass_nonneg (h.positive j) _)) _ ih
    simpa only [sq_abs] using disk (h.positive i) true

theorem credit {ρ : Λ → M} (h : Archive ρ) (a : Bool) (f : Λ → Label) :
    max (4 * score ρ a f - 3) 0 ≤ 2 * ∑ i, |bias (ρ i) a true| := by
  refine max_le ?_ (by positivity)
  have r := Finset.sum_le_sum (s := Finset.univ) (fun i _ => reward_le (h.positive i) a (f i))
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, block_total h] at r
  unfold score
  linarith

/-- Sharp upper boundary for all finite archives, including arbitrary
off-block coherences and setting-dependent reports. -/
theorem frontier {ρ : Λ → M} (h : Archive ρ) (f g : Λ → Label) :
    max (4 * score ρ true f - 3) 0 ^ 2 + max (4 * score ρ false g - 3) 0 ^ 2 ≤ 1 := by
  have d := disk_sum h Finset.univ
  rw [block_total h] at d
  have a := pow_le_pow_left₀ (le_max_right _ _) (credit h true f) 2
  have b := pow_le_pow_left₀ (le_max_right _ _) (credit h false g) 2
  linarith

theorem average {ρ : Λ → M} (h : Archive ρ) (f g : Λ → Label) :
    (score ρ true f + score ρ false g)/2 ≤ (6 + Real.sqrt 2)/8 :=
  ClockRead.archive _ _ _ _ _ (by positivity) (Real.sq_sqrt (by norm_num)) (frontier h f g)
    (by linarith [le_max_left (4 * score ρ true f - 3) 0])
    (by linarith [le_max_left (4 * score ρ false g - 3) 0])

theorem one_perfect {ρ : Λ → M} (h : Archive ρ) (f g : Λ → Label) (e : score ρ true f = 1) :
    score ρ false g ≤ 3/4 := by
  have u := ClockRead.archive_end _ _ _ _ (frontier h f g)
    (show 4 * score ρ true f ≤ 3 + max (4 * score ρ true f - 3) 0 by
      linarith [le_max_left (4 * score ρ true f - 3) 0])
    (show 4 * score ρ false g ≤ 3 + max (4 * score ρ false g - 3) 0 by
      linarith [le_max_left (4 * score ρ false g - 3) 0]) e
  linarith

end
end ReaderArchive
