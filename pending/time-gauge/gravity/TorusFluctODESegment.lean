import TorusFluctODESeries

/-! # One comparison step, valid in both time directions -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter
open scoped Topology ComplexConjugate

namespace Comparison
open Set
variable {K T t x δ : ℝ}

private theorem segment_mem (hx : |x| ≤ T) (ht : |t| ≤ T) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    |x + r * (t-x)| ≤ T := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx₁ (sub_nonneg.mpr hr.2),
      mul_le_mul_of_nonneg_left ht₁ hr.1]
  · nlinarith [mul_le_mul_of_nonneg_left hx₂ (sub_nonneg.mpr hr.2),
      mul_le_mul_of_nonneg_left ht₂ hr.1]

private theorem fence {g : ℝ → ℂ} {B B' : ℝ → ℝ}
    (h0 : ‖g 0‖ ≤ B 0) (hB : ∀ r, HasDerivAt B (B' r) r)
    (hg : ∀ r ∈ Icc (0:ℝ) 1, ∃ z, HasDerivAt g z r ∧ ‖z‖ ≤ B' r) :
    ‖g 1‖ ≤ B 1 := by
  have hgd (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (deriv g r) r ∧ ‖deriv g r‖ ≤ B' r := by
    obtain ⟨z, hz, hle⟩ := hg r hr
    rw [hz.deriv]
    exact ⟨hz, hle⟩
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := deriv g)
    (fun r hr => (hgd r hr).1.continuousAt.continuousWithinAt)
    (fun r hr => (hgd r (Ico_subset_Icc_self hr)).1.hasDerivWithinAt)
    h0 hB (fun r hr => (hgd r (Ico_subset_Icc_self hr)).2) (right_mem_Icc.mpr zero_le_one)

/-- Integrate the bound along the straight segment from `x` to `t`. -/
theorem step {f : ℝ → ℂ} (hK : 0 ≤ K) (p k : ℕ) (hx : |x| ≤ T) (ht : |t| ≤ T)
    (hxt : |t-x| ≤ 1) (h0 : ‖f x‖ ≤ δ)
    (hd : ∀ y : ℝ, |y| ≤ T → |y-x| ≤ 1 → ∃ z, HasDerivAt f z y ∧
      ‖z‖ ≤ δ + K * ((p:ℝ)+1) * (δ + majorant K (p+1) k |y-x|)) :
    ‖f t‖ ≤ (2 + K * ((p:ℝ)+1)) * δ + majorant K p (k+1) |t-x| := by
  let L := K * ((p:ℝ)+1)
  let g := fun r : ℝ => f (x + r * (t-x))
  let B := fun r : ℝ =>
    δ + (δ + L * δ) * |t-x| * r + majorant K p (k+1) (r * |t-x|)
  let B' := fun r : ℝ =>
    |t-x| * (δ + L * (δ + majorant K (p+1) k (r * |t-x|)))
  have hb : ∀ r, HasDerivAt B (B' r) r := by
    intro r
    have hu := (majorant_deriv K p k (r * |t-x|)).comp r
      ((hasDerivAt_id' r).mul_const |t-x|)
    have hv := ((hasDerivAt_id' r).const_mul ((δ + L * δ) * |t-x|)).const_add δ
    apply (hv.fun_add hu).congr_deriv
    dsimp [B', L]
    ring
  have hg0 : ‖g 0‖ ≤ B 0 := by simpa [g, B, majorant] using h0
  have hg (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ∃ z, HasDerivAt g z r ∧ ‖z‖ ≤ B' r := by
    have he : |x + r * (t-x) - x| = r * |t-x| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr.1]
    obtain ⟨z, hz, hz'⟩ := hd _ (segment_mem hx ht hr)
      (by rw [he]; exact mul_le_one₀ hr.2 (abs_nonneg _) hxt)
    have hf := hz.scomp r (((hasDerivAt_id' r).mul_const (t-x)).const_add x)
    refine ⟨_, hf, ?_⟩
    rw [one_mul, norm_smul, Real.norm_eq_abs]
    rw [he] at hz'
    exact mul_le_mul_of_nonneg_left hz' (abs_nonneg _)
  have hf := fence hg0 hb hg
  simp only [g, B, one_mul, add_sub_cancel, mul_one] at hf
  have hδ := (norm_nonneg _).trans h0
  have hL : 0 ≤ L := by unfold L; positivity
  refine hf.trans (add_le_add ?_ le_rfl)
  calc
    δ + (δ + L*δ) * |t-x| ≤ δ + (δ + L*δ) * 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hxt (by positivity))
    _ = (2 + K * ((p:ℝ)+1)) * δ := by unfold L; ring

#print axioms step

end Comparison

end ADM.Quantum.Osgood.Fluct
