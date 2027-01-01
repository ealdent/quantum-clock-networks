import SliceWeylPulseGrowth
import SlicePhaseBase

/-! # The same entire-vector majorant for every finite number compression -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open Filter Set
open Bounded
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {n N : ℕ} {a b : Mode → ℂ} {x : Core}

variable (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)

theorem project_preserves (N : ℕ) (hx : Below n x) : Below n (project N (embed x)) := by
  intro μ hm
  rw [project_entry,hx μ hm,ite_self]

theorem cutoff_power (N : ℕ) (hx : Below n x) (k : ℕ) :
    ∃ y : Core, (B N a ha h0 ^ k) (embed x) = embed y ∧ Below (n+k) y ∧
      ‖embed y‖ ≤ growth (mass a) n k * ‖embed x‖ := by
  induction k with
  | zero => exact ⟨x,rfl,hx,by simp⟩
  | succ k ih =>
    obtain ⟨y,he,hy,hh⟩ := ih
    let d := project N (embed y)
    have hd : Below (n+k) d := project_preserves N hy
    refine ⟨project N (embed (radiation a ha h0 d)),?_,
      project_preserves N (radiation_below ha h0 hd),?_⟩
    · rw [pow_succ',ContinuousLinearMap.mul_apply,he,B_apply]
    refine (project_norm _ _).trans ((radiation_norm ha h0 hd).trans ?_)
    rw [growth_succ,Nat.cast_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((project_norm N _).trans hh) (Real.sqrt_nonneg _)

theorem cutoff_norm (N : ℕ) (hx : Below n x) (k : ℕ) :
    ‖(B N a ha h0 ^ k) (embed x)‖ ≤ growth (mass a) n k * ‖embed x‖ := by
  obtain ⟨_,h,_,hb⟩ := cutoff_power ha h0 N hx k
  rwa [h]

theorem cutoff_exact (hx : Below n x) (k : ℕ) (hn : n+k ≤ N) :
    (B N a ha h0 ^ k) (embed x) = embed ((radiation a ha h0 ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih (by omega),pow_succ',
      Module.End.mul_apply,B_exact ha h0 (power_below ha h0 hx k) hn]

theorem cutoff_series (N : ℕ) (t : ℝ) (v : Space) :
    HasSum (fun k => coefficient (Complex.I * (t:ℂ)) k • (B N a ha h0 ^ k) v)
      (kick t (B N a ha h0) v) := by
  rw [kick,NormedSpace.exp_eq_exp ℝ ℂ]
  refine ((ContinuousLinearMap.apply ℂ Space v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) ((Complex.I * (t:ℂ)) • B N a ha h0))).congr_fun
      fun k => ?_
  rw [ContinuousLinearMap.apply_apply,smul_pow,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,smul_smul,coefficient,div_eq_mul_inv,mul_comm]

#print axioms cutoff_norm
#print axioms cutoff_exact
#print axioms cutoff_series

end ADM.Slice.Tidal.Fock.Pulse
