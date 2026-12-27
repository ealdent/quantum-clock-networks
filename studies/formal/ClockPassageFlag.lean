import Formal.ClockPassageJoint

/-!
Can a fixed process acting on the WHOLE experiment implement a rule that
dephases just the cycle? The test here is different from the two returns.
In both runs project onto the coherent GRID state. The input of the process
is the recorded state, possibly with an extra pure flag for the setting.
We solve the two-vector Gram matching problem with one spare environment mode.
-/
noncomputable section
namespace ClockNetwork.PassageFlag
open ClockNetwork.Passage
open scoped ComplexConjugate
open Complex Finset

/-- Contribution of the j-th record to ⟨grid | cycle⟩ on the balanced input. -/
def piece (j : Label) : ℂ :=
  ∑ i, conj (reader false j i / 2) * (reader true j i / 2)

theorem pieces (j : Label) :
    piece j = if j = 0 ∨ j = 2 then 1/4 else (1+I)/8 := by
  fin_cases j <;> simp [piece, Fin.sum_univ_four, reader, phase, map_ofNat, map_div₀] <;> ring

def overlap := ∑ j, piece j

theorem initial : normSq overlap = 5/8 := by
  have e : overlap = (3+I)/4 := by
    simp [overlap, Fin.sum_univ_four, pieces]
    ring
  rw [e]
  norm_num [Complex.normSq_div, Complex.normSq_apply]

theorem pinched : ∑ j, normSq (piece j) = 3/16 := by
  simp only [Fin.sum_univ_four, pieces]
  simp
  norm_num [Fin.sum_univ_four, pieces, Complex.normSq_div, Complex.normSq_apply]

theorem test {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∑ k, normSq (branch p piece k) = 5/8 - 7*p/16 := by
  rw [hidden_copy hp hu, pinched, ← overlap, initial]
  ring

variable {E : Type*} [Fintype E]

theorem cs (x y : E → ℂ) :
    normSq (∑ k, conj (x k) * y k) ≤ (∑ k, normSq (x k)) * ∑ k, normSq (y k) := by
  simp_rw [Complex.normSq_eq_norm_sq]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le univ (fun k => conj (x k) * y k)) 2) ?_
  simp_rw [norm_mul, Complex.norm_conj]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

/-- u is the environment of the perfectly preserved grid. y is the
environment component of the cycle output in the grid direction. -/
theorem necessary (u y : E → ℂ) (r : ℂ) (p : ℝ)
    (unit : ∑ k, normSq (u k) = 1)
    (gridTest : ∑ k, normSq (y k) = 5/8 - 7*p/16)
    (iso : ∑ k, conj (u k) * y k = overlap * r) :
    7*p ≤ 10 * (1 - normSq r) := by
  have h := cs u y
  rw [iso, map_mul, initial, unit, gridTest] at h
  linarith

/-- The environment may always contain an extra mode on which the cycle
has zero amplitude. Match any complex overlap inside the allowed disk. -/
theorem match_disk (y : E → ℂ) (z : ℂ) (h : 0 < ∑ k, normSq (y k))
    (bound : normSq z ≤ ∑ k, normSq (y k)) :
    ∃ u : Option E → ℂ, ∑ k, normSq (u k) = 1 ∧ ∑ k, conj (u (some k)) * y k = z := by
  let t := ∑ k, normSq (y k)
  have ht : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  let u : Option E → ℂ
    | none => Real.sqrt (1 - normSq z / t)
    | some k => conj z / (t:ℂ) * y k
  refine ⟨u, ?_, ?_⟩
  · have hn : 0 ≤ 1 - normSq z / t := sub_nonneg.mpr ((div_le_one h).mpr bound)
    rw [Fintype.sum_option]
    simp only [u, map_mul, Complex.normSq_div, Complex.normSq_conj, Complex.normSq_ofReal,
      Real.mul_self_sqrt hn, ← mul_sum]
    change _ + normSq z / (t*t) * t = 1
    have ht' : t ≠ 0 := h.ne'
    field_simp
    ring
  · have mul (v : ℂ) : conj v * v = (normSq v : ℂ) := by rw [mul_comm, Complex.mul_conj]
    simp only [u, map_mul, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal,
      mul_assoc, mul, ← mul_sum, ← Complex.ofReal_sum]
    exact div_mul_cancel₀ _ ht

/-- Exact input-side flag cost in the two-state Gram problem. r is the
inner product of the two pure setting flags. The output equation specifies
the cycle's canonical purification, adjoining one zero entry. -/
theorem sharp {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (r : ℂ) :
    (∃ u : Option (Option Label) → ℂ, ∑ k, normSq (u k) = 1 ∧
       ∑ k, conj (u (some k)) * branch p piece k = overlap * r) ↔
    7*p ≤ 10 * (1 - normSq r) := by
  constructor
  · rintro ⟨u,unit,iso⟩
    let y : Option (Option Label) → ℂ := fun k => Option.elim k 0 (branch p piece)
    apply necessary u y r p unit
    · simp only [Fintype.sum_option, y, Option.elim_none, Option.elim_some,
        map_zero, zero_add, test hp hu]
    · simpa [Fintype.sum_option, y] using iso
  · intro h
    apply match_disk
    · rw [test hp hu]
      linarith
    · rw [map_mul, initial, test hp hu]
      linarith

theorem no_flag (u y : E → ℂ) {p : ℝ} (hp : 0 ≤ p)
    (unit : ∑ k, normSq (u k) = 1)
    (gridTest : ∑ k, normSq (y k) = 5/8 - 7*p/16)
    (iso : ∑ k, conj (u k) * y k = overlap) : p = 0 := by
  have h := necessary u y 1 p unit gridTest (by simpa using iso)
  rw [map_one] at h
  linarith

/-- The same grid projection in both runs. All final modes, including the
environment, are partitioned into yes (x,y) and no (v,w). Only inner-product
preservation is used, so the two outputs may be arbitrarily impure. -/
theorem robust {D : Type*} [Fintype D] (x y : E → ℂ) (v w : D → ℂ)
    (r : ℂ) (g a : ℝ)
    (hx : ∑ k, normSq (x k) = g) (hy : ∑ k, normSq (y k) = a)
    (hv : ∑ k, normSq (v k) = 1-g) (hw : ∑ k, normSq (w k) = 1-a)
    (iso : (∑ k, conj (x k) * y k) + (∑ k, conj (v k) * w k) = overlap * r) :
    (g-a)^2 + (5/8)*normSq r ≤ 1 := by
  let b := ∑ k, conj (x k) * y k
  let d := ∑ k, conj (v k) * w k
  have hb : ‖b‖^2 ≤ g*a := by
    rw [← Complex.normSq_eq_norm_sq, ← hx, ← hy]
    exact cs x y
  have hd : ‖d‖^2 ≤ (1-g)*(1-a) := by
    rw [← Complex.normSq_eq_norm_sq, ← hv, ← hw]
    exact cs v w
  have e : 5/8 * normSq r ≤ (‖b‖+‖d‖)^2 := by
    rw [← initial, ← map_mul, ← iso, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le b d) 2
  have cross : 2*‖b‖*‖d‖ ≤ g*(1-g) + a*(1-a) := by
    have aux := mul_le_mul hb hd (sq_nonneg _) (le_trans (sq_nonneg _) hb)
    have hg : 0 ≤ g*(1-g) := by
      rw [← hv, ← hx]
      exact mul_nonneg (sum_nonneg fun _ _ => normSq_nonneg _)
        (sum_nonneg fun _ _ => normSq_nonneg _)
    have ha : 0 ≤ a*(1-a) := by
      rw [← hw, ← hy]
      exact mul_nonneg (sum_nonneg fun _ _ => normSq_nonneg _)
        (sum_nonneg fun _ _ => normSq_nonneg _)
    by_contra! h
    have hsq := pow_lt_pow_left₀ h (add_nonneg hg ha) (by decide : (2:ℕ) ≠ 0)
    nlinarith only [hsq, aux, sq_nonneg (g*(1-g)-a*(1-a))]
  linarith only [e, hb, hd, cross]

/-- A conservative falsification threshold for the fully pinched prediction
on the second input, with identical pure flags. -/
theorem full_threshold (g a : ℝ) (high : 4/5 ≤ g) (low : a ≤ 3/16)
    (physical : (g-a)^2 + (5/8)*normSq 1 ≤ 1) : False := by
  rw [map_one] at physical
  have h : (49/80:ℝ) ≤ g-a := by linarith
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 49/80) h 2]

/-- A relative minus sign on records 2 and 3 leaves each conditioned
ray unchanged. It makes the two joint preparations orthogonal, removing
the two-state obstruction. This is a coherent implementation detail. -/
def sign (j : Label) : ℂ := if j = 0 ∨ j = 1 then 1 else -1

theorem phase_control : (∀ j, normSq (sign j) = 1) ∧
    (∑ j, sign j * piece j) = 0 ∧ (∑ j, normSq (sign j * piece j)) = 3/16 := by
  have unit (j : Label) : normSq (sign j) = 1 := by unfold sign; split <;> simp
  refine ⟨unit, ?_, ?_⟩
  · simp [Fin.sum_univ_four, sign, pieces]
  · simpa only [map_mul, unit, one_mul] using pinched

end ClockNetwork.PassageFlag
