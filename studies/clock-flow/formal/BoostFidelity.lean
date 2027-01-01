import ClockFlow.Sharing
import ClockFlow.BoostPacking

/-! Loss in the entanglement fraction is at most the displacement
in the prepared vector. The decoder itself can be arbitrarily
sensitive to boosts. -/
noncomputable section
namespace ClockFlow.Broadcast
open Finset Module
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype D] [DecidableEq D]
variable {R U V : Block D E} {P Q : End ℝ E} {r : ℝ}

variable {k : ℕ} {x y : E} {F ε : ℝ}

theorem reflect (p : Clip P) (x : E) : ‖P x+P x-x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,
    ← two_smul ℝ,norm_smul,Real.norm_ofNat,real_inner_smul_left,real_inner_comm,p.value]
  ring

theorem shift (p : Clip P) (a : ‖x‖=1) (b : ‖y‖=1) :
    ‖P y‖^2 ≤ ‖P x‖^2 + ‖y-x‖ := by
  have w := real_inner_le_norm (y-x) (P (y+x)+P (y+x)-(y+x))
  rw [reflect p] at w
  have d := norm_add_le y x
  rw [a,b] at d
  have m := w.trans (mul_le_mul_of_nonneg_left d (norm_nonneg (y-x)))
  have c : inner ℝ x (P y)=inner ℝ y (P x) := by rw [← p.symm,real_inner_comm]
  simp only [map_add,inner_sub_left,inner_sub_right,inner_add_right,p.value,c,
    real_inner_self_eq_norm_sq,a,b,real_inner_comm x y] at m
  linarith

theorem fixed [Nonempty D] (W : Fin k → Block D E)
    (a : ∀ i, Apart R (W i)) (b : ∀ i j, i ≠ j → Apart (W i) (W j))
    (u : ‖x‖=1) (v : Fin k → E) (p : ∀ i, ‖v i‖=1)
    (f : ∀ i, ‖test R (W i) (v i)‖^2=F)
    (c : ∀ i, ‖v i-x‖ ≤ ε) (h : 0<k) :
    F ≤ (Fintype.card D:ℝ)⁻¹+(1-(Fintype.card D:ℝ)⁻¹)/k+ε := by
  have j := monogamy W a b x u
  rw [Fintype.card_fin] at j
  have g (i : Fin k) : F-ε ≤ ‖test R (W i) x‖^2 := by
    linarith [shift (project (a i)) u (p i),f i,c i]
  have d := (sum_le_sum (s := univ) (fun i _ => g i)).trans j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (Nat.cast_pos.mpr h)]
  linarith

end ClockFlow.Broadcast
