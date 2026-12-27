import Formal.ClockReadoutError

/-!
The sharp order of energy control for uniform probability estimates.
An error little-o of the gap controls every event. An explicit state
with energy asymptotic to 24/n^4 still changes a fixed remote readout.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token



open Filter Topology Intervention

theorem factor_limit : Tendsto factor atTop (𝓝 (3/10)) := by
  have z := tendsto_one_div_atTop_nhds_zero_nat
  have p := (((tendsto_const_nhds (x := (1:ℝ))).sub (z.const_mul 2)).const_mul 3).mul
    ((tendsto_const_nhds (x := (2:ℝ))).sub z)
  have q := ((tendsto_const_nhds (x := (2:ℝ))).add (z.pow 2)).const_mul 10
  have r := p.div q (by norm_num)
  norm_num at r
  refine r.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have k : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Pi.div_apply,factor]
  field_simp

theorem double_growth : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
  apply tendsto_atTop.2
  intro b; filter_upwards [eventually_ge_atTop b] with m h using by omega

theorem cost_limit : Tendsto (fun m : ℕ => ((2*m:ℕ):ℝ)^4 * cost m) atTop (𝓝 24) := by
  have z := tendsto_one_div_atTop_nhds_zero_nat
  have v := volume_limit.comp double_growth
  have d := v.mul ((tendsto_const_nhds (x := (2:ℝ))).add (z.pow 2))
  have h := (tendsto_const_nhds (x := (24:ℝ))).div d (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have k : (m:ℝ) > 0 := by exact_mod_cast hm
  have q := multiplicity_pos (2*m)
  simp only [Pi.div_apply,cost,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

variable {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]

theorem biased_limit {M : ℕ → ℕ} (growth : Tendsto M atTop atTop)
    (p : ∀ k, N k = 2*M k) (i j : ∀ k, ZMod (N k))
    (e : ∀ k, i k ≠ j k) (h : ∀ k, pos (i k) (j k) = M k) :
    Tendsto (fun k => observed (i k) (j k) true - observed (i k) (j k) false)
      atTop (𝓝 (1/40)) := by
  have a : Tendsto N atTop atTop := (double_growth.comp growth).congr'
    (Eventually.of_forall fun k => (p k).symm)
  have r : Tendsto (fun k => (pos (i k) (j k) : ℝ) / N k) atTop (𝓝 (1/2)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
    have d : (0:ℝ) < M k := by rw [← h]; exact_mod_cast pos_positive (e k)
    dsimp only
    rw [h,p]; push_cast; field_simp
  have c := (macroscopic a i j e (fun k => relay _ (i k) true) r).1
  have z := (factor_limit.comp growth).mul c
  norm_num at z
  exact z.congr' (Eventually.of_forall fun k => (distortion (e k) (p k) (h k)).symm)

theorem uniform_accuracy (growth : Tendsto N atTop atTop)
    {B : ℕ → Type} [∀ k, Fintype (B k)] (f : ∀ k, Policy (graph (N k)) (B k))
    (v : ∀ k, State (graph (N k)) (B k) → ℂ)
    (P : ∀ k, State (graph (N k)) (B k) → Prop)
    (unit : ∀ k, weight (v k) = 1)
    (small : Tendsto (fun k => (N k:ℝ)^4 * Token.energy (f k) (v k)) atTop (𝓝 0)) :
    Tendsto (fun k => (Token.chance (f k) (P k) - hit (P k) (v k))^2)
      atTop (𝓝 0) := by
  have a := small.div (lower_limit.comp growth) (by positivity)
  rw [zero_div] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
    (fun _ => sq_nonneg _) (fun k => ?_)
  have t := Token.stability (f k) (v k) (P k) (unit k)
  have d : (N k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (N k)
  exact t.trans_eq (by
    simp only [Pi.div_apply,Function.comp_apply,lower_eq]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ d),div_inv_eq_mul,mul_comm])

end ClockNetwork.Circle
