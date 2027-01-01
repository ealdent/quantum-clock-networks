import GowdyPairRigidity

/-! # Paired one-frequency propagation and tensor-product estimates -/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

/-- Our rotation sign implements evaluating a real Fourier mode at x + δ. -/
theorem translation_sign (a b k x δ : ℝ) :
    (rotation (k*δ) (a,b)).1 * Real.cos (k*x) +
      (rotation (k*δ) (a,b)).2 * Real.sin (k*x) =
    a * Real.cos (k*(x+δ)) + b * Real.sin (k*(x+δ)) := by
  simp only [rotation,mul_add,Real.cos_add,Real.sin_add]
  ring

theorem pair_deficit_bounds (M : Step) (h : M.det = 1) :
    1 - weight M ≤ 1 - 1/‖M.alpha‖ ∧ 1 - 1/‖M.alpha‖ ≤ ‖M.beta‖^2/2 := by
  have hq : weight M ^ 2 = 1/‖M.alpha‖ :=
    Real.sq_sqrt (one_div_nonneg.mpr (norm_nonneg _))
  have hp := weight_pos M h
  have hu := weight_le_one M h
  have hd := weight_deficit M h
  rw [← hq]
  constructor <;> nlinarith [sq_nonneg (1-weight M)]

theorem pair_deficit_iff {ι : Type*} (m : ι → Step) (hm : ∀ i, (m i).det = 1) :
    Summable (fun i => 1 - 1/‖(m i).alpha‖) ↔ Summable (fun i => ‖(m i).beta‖^2) := by
  constructor
  · intro hs
    exact (deficit_iff m hm).mp (Summable.of_nonneg_of_le
      (fun i => sub_nonneg.mpr (weight_le_one _ (hm i)))
      (fun i => (pair_deficit_bounds _ (hm i)).1) hs)
  · intro hs
    exact Summable.of_nonneg_of_le (fun i =>
      (sub_nonneg.mpr (weight_le_one _ (hm i))).trans (pair_deficit_bounds _ (hm i)).1)
      (fun i => (pair_deficit_bounds _ (hm i)).2) (hs.div_const 2)

theorem pair_evolve_self {k : ℝ} (hk : 0 < k) (s : Time) (f : H₂) :
    pair (evolve hk s s) (evolve hk s s) f = f := by
  refine ket₂_total.ext (A := pair (evolve hk s s) (evolve hk s s))
    (B := LinearIsometryEquiv.refl ℂ H₂) ?_ f
  rintro ⟨x,y⟩
  rw [pair_ket₂,evolve_self,evolve_self]
  rfl

theorem pair_evolve_comp {k : ℝ} (hk : 0 < k) (s t u : Time) (f : H₂) :
    pair (evolve hk t u) (evolve hk t u) (pair (evolve hk s t) (evolve hk s t) f) =
      pair (evolve hk s u) (evolve hk s u) f := by
  refine ket₂_total.ext
    (A := (pair (evolve hk s t) (evolve hk s t)).trans (pair (evolve hk t u) (evolve hk t u)))
    (B := pair (evolve hk s u) (evolve hk s u)) ?_ f
  rintro ⟨x,y⟩
  simp only [LinearIsometryEquiv.trans_apply,pair_ket₂,evolve_comp]

theorem pair_evolve_continuous {k : ℝ} (hk : 0 < k) (f : H₂) :
    Continuous (fun z : Time × Time => pair (evolve hk z.1 z.2) (evolve hk z.1 z.2) f) := by
  have ht (x : H) : Continuous (fun z : Time × Time => evolve hk z.1 z.2 x) :=
    by
      let σ : Time × Time → Time × Time × H := fun z => (z.1,z.2,x)
      have hσ : Continuous σ := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
      simpa only [σ,Function.comp_def] using (evolve_joint hk).comp hσ
  exact pair_continuous (A := fun z : Time × Time => evolve hk z.1 z.2)
    (B := fun z : Time × Time => evolve hk z.1 z.2) ht ht f

#print axioms translation_sign
#print axioms pair_deficit_bounds
#print axioms pair_deficit_iff
#print axioms pair_evolve_self
#print axioms pair_evolve_comp
#print axioms pair_evolve_continuous
end ADM.Gowdy.Weyl
