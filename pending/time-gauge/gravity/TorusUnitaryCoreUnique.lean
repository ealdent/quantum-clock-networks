import TorusUnitaryCore

/-! # Independence of the bounded approximation on a shared core. -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Core
attribute [local instance] Path.realE
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a M d : ℝ} {l : Filter ι}

/-- Once one approximation along a nontrivial filter fixes the propagator,
every other approximation agreeing with the same finite-particle data gives
exactly this propagator on the given window. -/
theorem compare {D : Scale E a} {A : ι → Path E} {κ : ι → ℝ} [l.NeBot]
    (ha : Agrees D A κ l) (L : Limit (family A κ) l a)
    {J : Type} {f : Filter J} {B : J → Path E} {θ : J → ℝ} (hb : Agrees D B θ f)
    (x : E) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in f, ∀ s t, |s| ≤ a → |t| ≤ a →
      ‖(B j).evolve (θ j) s t x - L.W s t x‖ < ε := by
  let g : Filter (ι ⊕ J) := l.map Sum.inl ⊔ f.map Sum.inr
  have hg : Tendsto (Sum.inl : ι → ι ⊕ J) l g := by
    show l.map Sum.inl ≤ l.map Sum.inl ⊔ f.map Sum.inr
    exact le_sup_left
  letI : g.NeBot := hg.neBot
  have hc : Agrees D (Sum.elim A B) (Sum.elim κ θ) g := by
    intro n δ hd
    unfold g
    rw [eventually_sup,eventually_map,eventually_map]
    simp only [Sum.elim_inl,Sum.elim_inr]
    exact ⟨ha n δ hd,hb n δ hd⟩
  obtain ⟨R⟩ := build hc
  have hl := R.uniform x ε he
  dsimp only [g] at hl
  rw [eventually_sup,eventually_map,eventually_map] at hl
  filter_upwards [hl.2] with j hj s t hs ht
  have hu := (R.tendsto x hs ht).comp hg
  simp only [Function.comp_def,family,Sum.elim_inl,Sum.elim_inr] at hu hj
  have heq : L.W s t x = R.W s t x := tendsto_nhds_unique (L.tendsto x hs ht) hu
  rw [heq]
  exact hj s t hs ht
#print axioms compare

end Core

end ADM.Quantum.TorusUnitary
