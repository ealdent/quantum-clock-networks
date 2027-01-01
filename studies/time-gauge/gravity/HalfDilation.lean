import HalfDilationAdjoint
import HalfDilationWeighted

/-! # Log-variance dilation at an arbitrary real rate
Use c = 3/2 for the proposed metric scaling. The polynomial core lives
in the positive variance space, with no upper cutoff on variance. -/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 235000

def physicalCore (c : ℝ) : Submodule ℂ (Weighted × Weighted) :=
  LinearMap.range (WJ.prod (((c:ℂ)*(-Complex.I)) • WJ.comp corrected))

def physicalGraph (c : ℝ) := (physicalCore c).topologicalClosure

theorem physical_iff {c : ℝ} (hc : c ≠ 0) (x y : Weighted) :
    (x,y) ∈ physicalGraph c ↔ (logChart x,(c:ℂ)⁻¹ • logChart y) ∈ operatorGraph := by
  have hn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  constructor
  · intro h
    have hclosed : IsClosed {v : Weighted × Weighted |
        (logChart v.1,(c:ℂ)⁻¹ • logChart v.2) ∈ operatorGraph} :=
      operatorCore.isClosed_topologicalClosure.preimage ((logChart.continuous.comp continuous_fst).prodMk
        (continuous_const.smul (logChart.continuous.comp continuous_snd)))
    refine closure_minimal (s:=(physicalCore c : Set (Weighted × Weighted))) ?_ hclosed h
    rintro _ ⟨p,rfl⟩
    change (logChart (WJ p),(c:ℂ)⁻¹ • logChart (((c:ℂ)*(-Complex.I)) • WJ (corrected p))) ∈ operatorGraph
    rw [logChart_WJ,map_smul,logChart_WJ,mul_smul,inv_smul_smul₀ hn]
    exact operatorCore.le_topologicalClosure ⟨p,rfl⟩
  · intro h
    have hclosed : IsClosed {v : H × H |
        (logChart.symm v.1,(c:ℂ) • logChart.symm v.2) ∈ physicalGraph c} :=
      (physicalCore c).isClosed_topologicalClosure.preimage
        ((logChart.symm.continuous.comp continuous_fst).prodMk
          (continuous_const.smul (logChart.symm.continuous.comp continuous_snd)))
    have hm : (logChart.symm (logChart x),(c:ℂ) • logChart.symm ((c:ℂ)⁻¹ • logChart y))
        ∈ physicalGraph c := by
      refine closure_minimal (s:=(operatorCore : Set (H × H))) ?_ hclosed h
      rintro _ ⟨p,rfl⟩
      change (logChart.symm (J p),(c:ℂ) • logChart.symm ((-Complex.I) • J (corrected p)))
        ∈ physicalGraph c
      rw [map_smul,smul_smul]
      exact (physicalCore c).le_topologicalClosure ⟨p,rfl⟩
    rwa [map_smul,smul_inv_smul₀ hn,logChart.symm_apply_apply,logChart.symm_apply_apply] at hm

theorem physical_selfadjoint {c : ℝ} (hc : c ≠ 0) (x y : Weighted) :
    (x,y) ∈ physicalGraph c ↔ ∀ u v, (u,v) ∈ physicalGraph c → ⟪u,y⟫_ℂ = ⟪v,x⟫_ℂ := by
  have hn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have eq (u v : Weighted) :
      ⟪logChart u,(c:ℂ)⁻¹ • logChart y⟫_ℂ = ⟪(c:ℂ)⁻¹ • logChart v,logChart x⟫_ℂ ↔
        ⟪u,y⟫_ℂ = ⟪v,x⟫_ℂ := by
    rw [inner_smul_right,inner_smul_left,logChart.inner_map_map,logChart.inner_map_map,
      map_inv₀,Complex.conj_ofReal,mul_right_inj' (inv_ne_zero hn)]
  rw [physical_iff hc,operator_selfadjoint]
  constructor
  · exact fun h u v hv => (eq u v).mp (h _ _ ((physical_iff hc u v).mp hv))
  · intro h u v huv
    obtain ⟨a,rfl⟩ := logChart.surjective u
    obtain ⟨b,hb⟩ := logChart.surjective ((c:ℂ) • v)
    have hv : (c:ℂ)⁻¹ • logChart b = v := by rw [hb,inv_smul_smul₀ hn]
    rw [← hv] at huv ⊢
    exact (eq a b).mpr (h a b ((physical_iff hc a b).mpr huv))

private theorem rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (c : ℝ) (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => f (c*t)) (c • v) 0 := by
  have k : HasDerivAt (fun t : ℝ => c*t) c 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul c
  exact (show HasDerivAt f v (c*0) by simpa only [mul_zero] using h).scomp 0 k

theorem scaled_derivative (c : ℝ) (p : ℂ[X]) :
    HasDerivAt (fun s => evolution (c*s) (WJ p)) (c • WJ (corrected p)) 0 :=
  rescale c (evolution_generator p)

theorem physical_generator {c : ℝ} (hc : c ≠ 0) (x y : Weighted) :
    (x,y) ∈ physicalGraph c ↔
      HasDerivAt (fun s => evolution (c*s) x) (Complex.I • y) 0 := by
  rw [physical_iff hc,operator_generator]
  constructor
  · intro h
    have k := rescale c h
    have hn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    rw [← Complex.coe_smul,smul_comm (c:ℂ) Complex.I,smul_inv_smul₀ hn] at k
    have m := (logChart.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 k
    change HasDerivAt (fun s => evolution (c*s) x) (logChart.symm (Complex.I • logChart y)) 0 at m
    rwa [map_smul,logChart.symm_apply_apply] at m
  · intro h
    have k := rescale c⁻¹ h
    simp only [mul_inv_cancel_left₀ hc] at k
    have m := (logChart.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 k
    change HasDerivAt (fun s => logChart (evolution s x)) (logChart ((c⁻¹ : ℝ) • Complex.I • y)) 0 at m
    simp only [logChart_evolution,← Complex.coe_smul,Complex.ofReal_inv,map_smul,
      smul_comm (c:ℂ)⁻¹ Complex.I] at m
    exact m

theorem physical_unique {c : ℝ} (hc : c ≠ 0) {x y z : Weighted}
    (hy : (x,y) ∈ physicalGraph c) (hz : (x,z) ∈ physicalGraph c) : y = z :=
  smul_right_injective _ Complex.I_ne_zero
    (((physical_generator hc x y).mp hy).unique ((physical_generator hc x z).mp hz))

theorem scaled_readout {c : ℝ} (hc : c ≠ 0) (r s : ℝ) :
    (Real.log (-Real.log (‖logEvent (measurableSet_Ioi (a:=r)) (evolution (c*s) (WJ 1))‖^2))
      - r) / c = s := by
  rw [weighted_probability,Real.log_exp,neg_neg,Real.log_exp,add_sub_cancel_left,
    mul_div_cancel_left₀ _ hc]

#print axioms uncorrected_scaled
#print axioms physical_iff
#print axioms physical_selfadjoint
#print axioms scaled_derivative
#print axioms physical_generator
#print axioms physical_unique
#print axioms scaled_readout
end ADM.Quantum.HalfFock.Dilation
