import ModularTime.BandKernel

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest CompactlySupported CompactlySupportedContinuousMap

namespace Band
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


variable {A : Device E} {a : ℝ} {u z : SeqR}

theorem GroundBand.centered (h : GroundBand A) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ InBand μ ∧ (∀ᵐ x ∂μ, x ≠ 0) ∧
      μ.real univ = A.p * (1-A.p) ∧ A.Spectral μ ∧ (∀ t, A.diff t = payoff μ t) := by
  haveI := nontrivial A
  obtain ⟨H,s,y,b,_,k,eq⟩ := h
  let F := calculus s y b
  have f := F.reads s eq
  refine ⟨_,inferInstance,F.law_band _,F.no_atom _ s ?_,f.total,f,change f⟩
  intro v e
  obtain ⟨c,rfl⟩ := k v e
  rw [inner_smul_left,perpendicular,mul_zero]

/-- The same uniform upper bound holds even if the zero eigenspace has
extra directions or the preparation is outside a cyclic subspace. -/
theorem all_clocks (h : Balanced a u z) (p : Small a) (A : Device E)
    (H : E →L[ℂ] E) (s : ∀ u v, ⟪H u,v⟫_ℂ = ⟪u,H v⟫_ℂ)
    (y : ∀ v, 0 ≤ (⟪v,H v⟫_ℂ).re) (b : ∀ v, ‖H v‖ ≤ ‖v‖)
    (eq : ∀ t v, HasDerivAt (fun r => A.U r v) (Complex.I • H (A.U t v)) t) :
    (∃ t, a ≤ t ∧ A.diff t ≤ guaranteed a u) ∧
    ((∀ t, a ≤ t → guaranteed a u ≤ A.diff t) ↔ A.p = 1/2 ∧ A.Spectral (trial a u)) := by
  haveI := nontrivial A
  let F := calculus s y b
  have g := h.clock p (F.law_band _) (F.reads s eq)
  refine ⟨g.1,fun k => ?_,fun k => ?_⟩
  · obtain ⟨w,q⟩ := g.2.mp k
    exact ⟨w,q ▸ F.reads s eq⟩
  haveI := trial_finite a h.radius.sum
  exact (h.clock p (trial_support a u).band k.2).2.mpr ⟨k.1,rfl⟩

theorem GroundBand.optimum (b : GroundBand A) (h : Balanced a u z) (p : Small a) :
    (∃ t, a ≤ t ∧ A.diff t ≤ guaranteed a u) ∧
    ((∀ t, a ≤ t → guaranteed a u ≤ A.diff t) ↔ A.p = 1/2 ∧ A.Spectral (trial a u)) := by
  obtain ⟨H,s,y,d,_,_,e⟩ := b
  exact all_clocks h p A H s y d e

/-- Maximin equality, including both the physical witness and the universal
comparison. Neither side has a representation hypothesis. -/
theorem sharp (a : ℝ) (ha : 0 < a) (hs : a ≤ 1/4) :
    ∃ u z : SeqR, Balanced a u z ∧
      (∃ A : Device (Space (extend (trial a u) (1/2))), GroundBand A ∧
        A.Spectral (trial a u) ∧ A.p = 1/2 ∧ IsLeast (A.diff '' Ici a) (guaranteed a u)) ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (A : Device V), GroundBand A →
          (∃ t, a ≤ t ∧ A.diff t ≤ guaranteed a u) ∧
          ((∀ t, a ≤ t → guaranteed a u ≤ A.diff t) ↔ A.p = 1/2 ∧ A.Spectral (trial a u)) := by
  obtain ⟨u,z,h,_,k⟩ := attained a ha hs
  refine ⟨u,z,h,k,?_⟩
  intro V _ _ _ A g
  exact g.optimum h ⟨ha,hs⟩

end Band
end ModularTime.Alarm

