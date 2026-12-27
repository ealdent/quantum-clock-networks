import Formal.ClockLampFrameBlend

/-!
For any three complex amplitudes with matching component
magnitudes, four phase outcomes suffice to attain the overlap
bound. This assertion concerns free phases.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable (u v : Fin 3 → ℂ) (h : Balanced u v)
include h

abbrev Four := Bool ⊕ Bool

theorem positive {m : ℝ} (e : 0 < m) (r : area u v = m^2) :
    ∃ p : Pattern Four (Fin 3), p.Complete ∧ p.gain u v = m := by
  have g : (m⁻¹)^2 * area u v = 1 := by rw [r,inv_pow,inv_mul_cancel₀ (by positivity)]
  obtain ⟨p,x⟩ := signs u v h g
  obtain ⟨q,y⟩ := signs u v h (show (-m⁻¹)^2 * area u v = 1 by rw [neg_sq,g])
  have l := p.orthogonal q u v x y
  refine ⟨p.blend q,l,le_antisymm ?_ ?_⟩
  · have c := (p.blend q).limit l u v (same _ _ h)
    rwa [LampLimit.edge,← area,r,Real.sqrt_sq e.le] at c
  have a := signed u v p _ h x
  have b := signed u v q _ h y
  rw [r,sq,inv_mul_cancel_left₀ e.ne',abs_of_pos e] at a
  rw [r,neg_mul,sq,inv_mul_cancel_left₀ e.ne',abs_neg,abs_of_pos e] at b
  rw [Pattern.combined]
  linarith

omit h in
theorem flat : ∃ p : Pattern Four (Fin 3), p.Complete := by
  let f : Fin 3 → ℂ := ![1,1,0]
  let g : Fin 3 → ℂ := ![1,-1,0]
  have k : Balanced f g := by intro i; fin_cases i <;> simp [f,g]
  have t : area f g = 2^2 := by norm_num [area,weight,overlapSum,f,g,Fin.sum_univ_succ]
  obtain ⟨p,c,_⟩ := positive f g k (by norm_num) t
  exact ⟨p,c⟩

theorem core :
    ∃ p : Pattern Four (Fin 3), p.Complete ∧ p.gain u v = edge u v := by
  by_cases g : 0 < area u v
  · exact positive _ _ h (Real.sqrt_pos.mpr g) (Real.sq_sqrt g.le).symm
  obtain ⟨p,c⟩ := flat
  refine ⟨p,c,le_antisymm (p.limit c u v (same _ _ h)) ?_⟩
  rw [LampLimit.edge,← area,Real.sqrt_eq_zero_of_nonpos (not_lt.mp g)]
  exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (p.positive i).le (abs_nonneg _)) (by norm_num)

end ClockNetwork.LampFrame
