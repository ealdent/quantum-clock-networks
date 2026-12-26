import ClockFlow.TwoRows
import ClockFlow.HalfSignal

/-! The response at offset -1 and the return readings are consecutive
moments with alternating signs. The finite test costs N return readings. -/
noncomputable section
namespace ClockFlow.FiniteSignal
open Real Finset Arrow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : E ≃ₗᵢ[ℝ] E} {a b : E} {j k m : ℕ} {t : ℝ}

def step (U : E ≃ₗᵢ[ℝ] E) := U.trans (LinearIsometryEquiv.neg ℝ)

def delta (V : E ≃ₗᵢ[ℝ] E) (a b : E) (k : ℕ) :=
  inner ℝ b (tick V k (a-V a))

theorem tick_step (U : E ≃ₗᵢ[ℝ] E) (k : ℕ) (a : E) :
    tick (step U) k a = ((-1:ℝ)^k) • tick U k a := by
  induction k with
  | zero => rw [Nat.cast_zero,origin,origin,pow_zero,one_smul]
  | succ k ih =>
    rw [Nat.cast_succ,add_comm,join,join,ih,tick,tick,zpow_one]
    change -U ((-1:ℝ)^k • tick U k a) = _ • U (tick U k a)
    rw [pow_succ,map_smul,mul_smul,neg_one_smul,smul_neg]

variable (P : Polar E) (a b : E)
theorem first : delta (step P.U) a (P.tune b) 0 = 2*P.probe a b (-1) := by
  rw [delta,Nat.cast_zero,origin,P.adjacent,doublet,tick,zpow_one]
  change inner ℝ _ (a- -P.U a) = _
  rw [sub_neg_eq_add]

theorem returned (k : ℕ) :
    delta (step P.U) a (P.tune b) (k+1) =
      (-1:ℝ)^(k+1) * (2*P.probe a b k) := by
  have h : a-step P.U a = doublet P.U a := by
    rw [doublet,tick,zpow_one]
    exact sub_neg_eq_add _ _
  rw [delta,tick_step,h,real_inner_smul_right,Nat.cast_succ,doublet_at,inner_add_right,
    P.reading]

def tilt (N : ℕ) := π/2/((N:ℝ)+2)

theorem tilt_pos (N : ℕ) : 0 < tilt N := by unfold tilt; positivity

theorem tilt_cos (N : ℕ) : 0 < cos (tilt N) := by
  apply cos_pos_of_mem_Ioo
  refine ⟨by linarith [pi_pos,tilt_pos N],?_⟩
  rw [tilt,div_lt_iff₀ (by positivity)]
  nlinarith [pi_pos, show (0:ℝ) ≤ N by positivity]

theorem tuned (N : ℕ) : cos (angles (tilt N) (N+1)) = 0 := by
  have h : angles (tilt N) (N+1) = π/2 := by
    rw [angles,Nat.cast_succ,tilt]
    field_simp
    ring
  rw [h,cos_pi_div_two]

theorem main_row (V : E ≃ₗᵢ[ℝ] E) (a b : E) (N : ℕ) :
    inner ℝ b (X V a (tilt N) (N+1)) =
      ∑ k ∈ range N, ((line (tilt N) (N+1) (k+1)).1 * delta V a b (k+1)) +
        cos (tilt N)^(N+2) * delta V a b 0 := by
  unfold X applyRow
  rw [tuned,zero_smul,zero_add,inner_sum,sum_range_succ']
  simp only [initial,tuned,sub_zero,real_inner_smul_right,delta]

end ClockFlow.FiniteSignal
