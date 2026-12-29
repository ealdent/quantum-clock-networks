import DustTowerSolutions

/-!
# Completion of reduced histories

Density holds for entire strong histories in the topology of uniform
convergence on all real readings. The difference norm at any time is
exactly the difference norm at zero.
-/

noncomputable section
namespace DustEnergy.Towers
open MeasureTheory Filter
open scoped InnerProductSpace Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable (T : Towers H) (B : Band)

theorem solves_from (x : T.Space B) (f : ℝ → T.Space B) :
    T.Solution B f ∧ f 0 = x ↔ f = (fun t => T.evolve B t x) := by
  constructor
  · rintro ⟨h,e⟩
    funext t
    rw [(T.solution_iff B f).mp h t, e]
  · rintro rfl
    exact ⟨fun t => T.schrodinger B t x, by simp only [T.evolve_zero, ContinuousLinearMap.one_apply]⟩

theorem uniform_approximants {f : ℝ → T.Space B} (h : T.Solution B f) :
    ∃ seq : ℕ → W, TendstoUniformly (fun n t => T.evolve B t (T.encode B (seq n))) f atTop := by
  obtain ⟨seq,hs⟩ := T.approximants B (f 0)
  refine ⟨seq,Metric.tendstoUniformly_iff.mpr fun ε he => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hs ε he] with n hn t
  rw [(T.solution_iff B f).mp h t, dist_eq_norm, ← map_sub,
    T.evolve_norm, ← dist_eq_norm, dist_comm]
  exact hn

/-- Summary for a fixed inner product and the operator whose powers
define the decomposition. These fields are proved together below. -/
structure FullDynamics : Prop where
  injective : Function.Injective (T.encode B)
  dense : DenseRange (T.encode B)
  positive : ∀ p : W, p ≠ 0 → 0 < (⟪T.encode B p,T.encode B p⟫_ℂ).re
  extension : ∀ p, T.energy B (T.encode B p) = T.encode B (H p)
  unique : ∀ A : T.Space B →L[ℂ] T.Space B,
    (∀ p, A (T.encode B p) = T.encode B (H p)) → A = T.energy B
  selfAdjoint : IsSelfAdjoint (T.energy B)
  negative : ∀ f : T.Space B, f ≠ 0 → (⟪f,T.energy B f⟫_ℂ).re < 0
  unitary : ∀ t, T.evolve B t ∈ _root_.unitary (T.Space B →L[ℂ] T.Space B)
  strong : ∀ (x : T.Space B) (f : ℝ → T.Space B),
    T.Solution B f ∧ f 0 = x ↔ f = (fun t => T.evolve B t x)
  separate : ∀ f : T.Space B, f ≠ 0 → ∀ s t : ℝ, s ≠ t →
    ¬ ∃ z : ℂ, T.evolve B s f = z • T.evolve B t f
  approx : ∀ f : ℝ → T.Space B, T.Solution B f →
    ∃ seq : ℕ → W, TendstoUniformly (fun n t => T.evolve B t (T.encode B (seq n))) f atTop

theorem full_dynamics : T.FullDynamics B where
  injective := T.encode_injective B
  dense := T.encode_dense B
  positive := T.form_positive B
  extension p := (T.intertwines B p).symm
  unique := T.unique_extension B
  selfAdjoint := T.energy_selfAdjoint B
  negative := T.energy_negative B
  unitary := T.evolve_unitary B
  strong := T.solves_from B
  separate _ hf _ _ h := T.separate B hf h
  approx _ h := T.uniform_approximants B h

#print axioms solves_from
#print axioms uniform_approximants
#print axioms full_dynamics
end DustEnergy.Towers
