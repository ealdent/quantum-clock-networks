import GowdyOrbitReadGram

/-! # A unit overlap is equivalent to degeneracy of the Gram matrix -/
noncomputable section
namespace ADM.Gowdy.OrbitRead
open Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Physical OrbitLimit
open scoped InnerProductSpace ComplexConjugate
variable {X Y X' Y' : ℕ → ℝ} {r t : ℝ}

variable {x y : fixed}

theorem singular (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖⟪x,y⟫_ℂ‖^2 = 1)
    (a b : fixed) : Degenerate x y a b := by
  have hnx : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ one_ne_zero : ‖x‖ ≠ 0)
  have hny : y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ one_ne_zero : ‖y‖ ≠ 0)
  have he : ‖⟪x,y⟫_ℂ‖ = ‖x‖ * ‖y‖ := by
    rw [hx,hy,mul_one]
    nlinarith [norm_nonneg ⟪x,y⟫_ℂ]
  obtain ⟨c,_,hc⟩ := (norm_inner_eq_norm_iff hnx hny).mp he
  rw [Degenerate,hc,inner_smul_left,inner_smul_left]
  ring

theorem perfect (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : Degenerate x y x y) :
    ‖⟪x,y⟫_ℂ‖^2 = 1 := by
  rw [Degenerate,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hx,hy,
    ←inner_conj_symm y x] at h
  have hm : ((‖⟪x,y⟫_ℂ‖^2 : ℝ):ℂ) = 1 := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,←h]
    simp
  exact_mod_cast hm

#print axioms singular
#print axioms perfect

end ADM.Gowdy.OrbitRead
