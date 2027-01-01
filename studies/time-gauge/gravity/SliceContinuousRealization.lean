import SliceContinuousRealizationFinite
import SliceContinuousApproxEffect

/-! # The finite meter models and their precise closure criterion -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Filter Sample
open Sample.Binary (site)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
variable {Ω ι E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Ω → Frame} {A : Surface} {l : Cov} {P : ι → Op E} {D : Readout Ω E}

namespace Realization

theorem finite_acts (F : Ω → Frame) (σ : ι → Ω) (i₀ : ι) (l : Cov) (h : ℝ)
    (P : ι → Op E) (hs : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i v, 0 ≤ (⟪v,P i v⟫_ℂ).re) (ht : ∑ i, P i = 1) :
    Acts F (finite σ P hs hp ht) l h 0 (domain (Multi.chart (F ∘ σ) i₀) site E)
      (Multi.gen (F ∘ σ) i₀ P h (regular_one site) (regular_zero site))
      (Multi.gen (F ∘ σ) i₀ P h (reg l) (regular_zero site))
      (Multi.raised (F ∘ σ) i₀ P h (regular_one site) (regular_zero site)
        (reg l) (regular_zero site)) :=
  acts σ i₀ h (average_apply σ P) F l

/-- The rank-one evaluation laws hold for every finite readout. Exactness on
all regular smearings is a separate, stricter requirement on those weights. -/
theorem classification (F : Ω → Frame) (σ : ι → Ω) (i₀ : ι) (h : ℝ)
    (P : ι → Op E) (hs : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i v, 0 ≤ (⟪v,P i v⟫_ℂ).re) (ht : ∑ i, P i = 1) (hh : h ≠ 0) :
    (∀ l : Cov, Acts F (finite σ P hs hp ht) l h 0
      (domain (Multi.chart (F ∘ σ) i₀) site E)
      (Multi.gen (F ∘ σ) i₀ P h (regular_one site) (regular_zero site))
      (Multi.gen (F ∘ σ) i₀ P h (reg l) (regular_zero site))
      (Multi.raised (F ∘ σ) i₀ P h (regular_one site) (regular_zero site)
        (reg l) (regular_zero site))) ∧
    (Ensemble.Exact (F ∘ σ) i₀ P h ↔ Cone.Compatible (F ∘ σ) P) :=
  ⟨fun l => finite_acts F σ i₀ l h P hs hp ht,Cone.exact_iff hs hp ht hh⟩

theorem mesh_acts (F : Ω → Frame) (D : Readout Ω E) (b : Mesh Ω) (i₀ : ↥b.sites)
    (l : Cov) (h : ℝ) :
    let q := finite Subtype.val (b.effect D) (b.effect_self D) (b.effect_pos D) (b.effect_total D)
    (∀ p, q.avg p = b.sample D p) ∧
    Acts F q l h 0 (domain (Multi.chart (F ∘ Subtype.val) i₀) site E)
      (Multi.gen (F ∘ Subtype.val) i₀ (b.effect D) h (regular_one site) (regular_zero site))
      (Multi.gen (F ∘ Subtype.val) i₀ (b.effect D) h (reg l) (regular_zero site))
      (Multi.raised (F ∘ Subtype.val) i₀ (b.effect D) h (regular_one site) (regular_zero site)
        (reg l) (regular_zero site)) :=
  ⟨average_apply Subtype.val (b.effect D),
    finite_acts F Subtype.val i₀ l h (b.effect D) (b.effect_self D) (b.effect_pos D) (b.effect_total D)⟩

#print axioms finite_acts
#print axioms classification
#print axioms mesh_acts
end Realization
end ADM.Slice.ContinuousMeter
