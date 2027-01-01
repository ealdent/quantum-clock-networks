import SliceContinuousRealizationEinstein

/-! # A finite instrument cannot reproduce all functions of the shear -/
noncomputable section
namespace ADM.Slice.ContinuousMeter.Realization.Integral
open Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

theorem no_finite {Ω ι : Type} [TopologicalSpace Ω] [CompactSpace Ω] [Fintype ι]
    {κ : ℝ → Ω} (hc : Continuous κ) (hκ : Function.Surjective κ)
    (f : C(Ω,ℝ)) (hf : (Set.range f).Infinite) (σ : ι → Ω) (P : ι → Op H) :
    ∃ g : C(ℝ,ℝ), (readout hc).avg (g.comp f) ≠
      Cone.weighted Finset.univ P (fun i => g (f (σ i))) := by
  classical
  obtain ⟨_,⟨ξ,rfl⟩,hy⟩ := hf.exists_notMem_finite
    (Set.finite_range (fun i => f (σ i)))
  let g : C(ℝ,ℝ) := ⟨fun x => ∏ i, (x - f (σ i)),by fun_prop⟩
  have hg (i : ι) : g (f (σ i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hne : g (f ξ) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun i _ => sub_ne_zero.mpr fun h => hy ⟨i,h.symm⟩
  refine ⟨g,fun he => hne ?_⟩
  simp only [Cone.weighted,hg,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero] at he
  have hspec := spectrum_eq hc hκ (g.comp f)
  rw [he,← map_zero (readout hc).avg,spectrum_eq hc hκ] at hspec
  have hmem : g (f ξ) ∈ Set.range (g.comp f) := ⟨ξ,rfl⟩
  rw [← hspec] at hmem
  exact hmem.choose_spec.symm

theorem shear_no_finite {s c a T ε p : ℝ} {u : Atlas s c} {j : Fin 5}
    {γ : ℝ → Quantum.TorusAtlas.State} (b : Gauge u) (q : Launch u a j p T ε γ)
    {ι : Type} [Fintype ι] (σ : ι → Band (family b q)) (P : ι → Op H) :
    ∃ g : C(ℝ,ℝ), (instrument (family b q)).avg (g.comp (shearSignal b q)) ≠
      Cone.weighted Finset.univ P (fun i => g (shearSignal b q (σ i))) := by
  apply no_finite (index_cont _) (onto b q)
  obtain ⟨α,β,h,hsub⟩ := shear_interval b q
  rw [shear_spectrum b q] at hsub
  exact (Set.Icc_infinite h).mono hsub

#print axioms no_finite
#print axioms shear_no_finite
end ADM.Slice.ContinuousMeter.Realization.Integral
