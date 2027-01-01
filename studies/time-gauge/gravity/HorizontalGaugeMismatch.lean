import HorizontalGaugeMomentum

/-! # Any sequence of typical nearby times forces zero momentum

Only normalized Gram identities at a sequence of nonzero times
approaching zero are used. The unknown angular profile, even if
transported by the moving history, cancels from both equations. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open Angular Matrix
namespace Canonical


def Compatible (Y F : ℝ → Table) (t : ℝ) : Prop :=
  3 * Pairing F F t = 4 * Pairing Y Y t ∧
  3 * Pairing Y F t = 2 * Pairing Y Y t

theorem derivative_test {f g : ℝ → ℝ} {a b : ℝ} {τ : ℕ → ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (ht : Tendsto τ atTop (𝓝[≠] 0)) (he : ∀ n, f (τ n) = g (τ n)) :
    a = b := by
  have ht' := tendsto_nhdsWithin_iff.mp ht
  have h0 : f 0 = g 0 :=
    tendsto_nhds_unique (hf.continuousAt.tendsto.comp ht'.1)
      ((hg.continuousAt.tendsto.comp ht'.1).congr (fun n => (he n).symm))
  apply tendsto_nhds_unique (hf.tendsto_slope_zero.comp ht)
  exact (hg.tendsto_slope_zero.comp ht).congr fun n => by
    simp only [Function.comp_apply,zero_add,he,h0]

variable {C P : Table} {l : ℝ} {Y F : ℝ → Table} {τ : ℕ → ℝ}

theorem test (hp : Direction P) (hy : Rate Y (dy l C)) (hy0 : Y 0 = 1)
    (hf : Rate F (df l C P)) (hf0 : F 0 = (2:ℝ) • P)
    (ht : Tendsto τ atTop (𝓝[≠] 0)) (hc : ∀ n, Compatible Y F (τ n)) :
    l * C.trace = 0 ∧ l * (C*P).trace = 0 := by
  have d := volume hy hy0
  have h1 := derivative_test ((direction hp hf hf0).const_mul 3) (d.const_mul 4)
    ht (fun n => (hc n).1)
  have h2 := derivative_test ((mixed hp hy hy0 hf hf0).const_mul 3) (d.const_mul 2)
    ht (fun n => (hc n).2)
  constructor <;> linarith

def axis (w : V) : Table := (w ⬝ᵥ w)⁻¹ • vecMulVec w w

theorem axis_is_direction (w : V) (hw : w ⬝ᵥ w ≠ 0) : Direction (axis w) := by
  refine ⟨by rw [axis,transpose_smul,transpose_vecMulVec],
    by rw [axis,trace_smul,trace_vecMulVec,smul_eq_mul,inv_mul_cancel₀ hw],?_⟩
  rw [axis,smul_mul_assoc,mul_smul_comm,vecMulVec_mul_vecMulVec]
  ext i j
  simp only [Matrix.smul_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  field_simp

theorem vanish (hs : Cᵀ = C)
    (hz : ∀ w : V, w ⬝ᵥ w ≠ 0 → l * (C * axis w).trace = 0) : l • C = 0 := by
  have hall (w : V) : l * ((C *ᵥ w) ⬝ᵥ w) = 0 := by
    by_cases h : w ⬝ᵥ w = 0
    · have he : w = 0 := by
        ext i
        have hi : w i * w i ≤ w ⬝ᵥ w := Finset.single_le_sum
          (f:=fun j => w j*w j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        change w i = 0
        nlinarith
      simp [he]
    have ht := hz w h
    rw [axis,mul_smul_comm,trace_smul,mul_vecMulVec,trace_vecMulVec,smul_eq_mul,
      mul_left_comm] at ht
    exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero h)
  ext i j
  have h := hall (Pi.single i 1 + Pi.single j 1)
  have h1 := hall (Pi.single i 1)
  have h2 := hall (Pi.single j 1)
  simp only [mulVec_add,mulVec_single_one,dotProduct_add,dotProduct_single,mul_one,
    Matrix.col,Pi.add_apply,hs,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at h h1 h2 ⊢
  have e : C j i = C i j := congrArg (fun T : Table => T i j) hs
  rw [e] at h
  linarith

/-- C is the canonical momentum transported to the launch frame.
There is no assumption of a sign, nonzero trace or positivity. -/
theorem canonical_zero (hs : Cᵀ = C) (hy : Rate Y (dy l C)) (hy0 : Y 0 = 1)
    (probes : ∀ w : V, w ⬝ᵥ w ≠ 0 → ∃ (F : ℝ → Table) (τ : ℕ → ℝ),
      Rate F (df l C (axis w)) ∧ F 0 = (2:ℝ) • axis w ∧ Tendsto τ atTop (𝓝[≠] 0) ∧
      ∀ n, Compatible Y F (τ n)) : l • C = 0 := by
  apply vanish hs
  intro w hw
  have hp := axis_is_direction w hw
  obtain ⟨F,τ,hf,hf0,ht,hc⟩ := probes _ hw
  exact (test hp hy hy0 hf hf0 ht hc).2

#print axioms test
#print axioms vanish
#print axioms canonical_zero
end Canonical
end ADM.MovingGauge.Horizontal
