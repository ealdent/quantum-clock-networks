import DeSitterPhysicalOverlap
import QuantumOptimal

/-! # Exact clock ambiguity and sharp one-copy discrimination risk -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Binary
variable (e : Catalog) (c s d t : ℝ)

/-- Equality of two binary probabilities at any one chosen site is equivalent
to equality of all binary data in the physical clock family. -/
theorem two_tests (i : ℕ) :
    (prob (probe e i 1 1) (state e d t) = prob (probe e i 1 1) (state e c s) ∧
     prob (probe e i 1 (-1)) (state e d t) = prob (probe e i 1 (-1)) (state e c s)) ↔
      rate d t = rate c s := by
  constructor
  · rintro ⟨h₁,h₂⟩
    apply Odd.pow_injective (show Odd 3 from ⟨1,rfl⟩)
    change rate d t ^ 3 = rate c s ^ 3
    rw [← contrast_eq e d t i,← contrast_eq e c s i]
    simp only [contrast,signal,h₁,h₂]
  · intro h
    obtain ⟨z,hz,hz'⟩ := (phase_iff e c s d t).mpr h
    rw [hz',phase_prob _ hz,phase_prob _ hz]
    exact ⟨rfl,rfl⟩

theorem equivalent :
    (∀ A : Observable e, Effect A → prob A (state e d t) = prob A (state e c s)) ↔
      rate d t = rate c s := by
  constructor
  · intro h
    exact (two_tests e c s d t 0).mp ⟨h _ (probe_effect _ _ _ _),h _ (probe_effect _ _ _ _)⟩
  · intro h A _
    obtain ⟨z,hz,hz'⟩ := (phase_iff e c s d t).mpr h
    rw [hz',phase_prob _ hz]

theorem agrees_with_volume (hc : c ≠ 0) (i : ℕ) :
    probeTime e c (evolution e c s t (state e c s)) i = reading c (slice c t) := by
  rw [transports,time_from_probe e c t i hc,reads c t hc]

def optimum := (1 - √(1-Real.exp (-2 * loss e c s d t)^2))/2

theorem sharp :
    (∀ A : Observable e, Effect A → optimum e c s d t ≤ risk A (state e c s) (state e d t)) ∧
    (∃ A : Observable e, Effect A ∧ (∀ x, A (A x) = A x) ∧
      risk A (state e c s) (state e d t) = optimum e c s d t) := by
  unfold optimum
  rw [← overlap]
  obtain ⟨A,ha,_,hp,he⟩ := optimal (unit e c s) (unit e d t)
  exact ⟨fun _ h => lower h (unit e c s) (unit e d t),A,ha,hp,he⟩

/-- An optimal projector can even be chosen in the ambient space commuting
with every spatial translation. The alternative times are specified first. -/
theorem sharp_invariant :
    ∃ A : Space →ₗ[ℂ] Space, Effect A ∧ (∀ x, A (A x) = A x) ∧
      (∀ u x, shift e u (A x) = A (shift e u x)) ∧
      risk A (state e c s).val (state e d t).val = optimum e c s d t := by
  obtain ⟨A,ha,hp,he⟩ := (sharp e c s d t).2
  refine ⟨extend e A,extend_effect e ha,?_,extend_invariant e A,?_⟩
  · intro x
    rw [extend_apply e A x,extend_fixed,hp]
  · rw [risk,extend_prob,extend_prob,Submodule.orthogonalProjection_mem_subspace_eq_self,
      Submodule.orthogonalProjection_mem_subspace_eq_self]
    exact he

theorem optimum_positive : 0 < optimum e c s d t := by
  obtain ⟨A,ha,_,he⟩ := (sharp e c s d t).2
  rw [← he]
  exact positive_risk ha (unit e c s) (unit e d t) (overlap_positive e c s d t)

theorem improves_iff : optimum e c s d t < 1/2 ↔ rate d t ≠ rate c s := by
  constructor
  · intro h he
    obtain ⟨A,ha,_,hr⟩ := (sharp e c s d t).2
    rw [← hr,risk,(equivalent e c s d t).mpr he A ha] at h
    linarith
  · intro h
    have hn : ‖⟪state e c s,state e d t⟫_ℂ‖ < 1 := by
      have hle := norm_inner_le_norm (𝕜 := ℂ) (state e c s) (state e d t)
      rw [unit,unit,one_mul] at hle
      exact lt_of_le_of_ne hle fun he => h ((phase_iff e c s d t).mp (parallel e c s d t he))
    have hv : 0 < 1-‖⟪state e c s,state e d t⟫_ℂ‖^2 := by
      nlinarith [overlap_positive e c s d t]
    rw [optimum,← overlap]
    linarith [Real.sqrt_pos.mpr hv]

#print axioms two_tests
#print axioms equivalent
#print axioms agrees_with_volume
#print axioms sharp
#print axioms sharp_invariant
#print axioms optimum_positive
#print axioms improves_iff

end ADM.Quantum.HJ.Flow.DeSitter.Torus
