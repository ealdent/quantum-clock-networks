import Formal.ClockWallHarmonic

/-!
For a frustrated ring let L be lcm(n,q). The first positive
Rayleigh quotient above the entire ground space is asymptotic to
8π²/(n² L²), uniformly over the number of colors and the local tables.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))
variable (e : (n:ZMod q) ≠ 0)

theorem low_eq : low n q = (branchFactor n (baseRate (n.lcm q))⁻¹)⁻¹ := by
  have k := base_pos (n:=n.lcm q)
  have m := multiplicity_pos n
  rw [low,high,branchFactor]
  field_simp
  ring

include e in
theorem estimates :
    0 < low n q ∧ low n q ≤ excitation F h q ∧ excitation F h q ≤ high n q := by
  have t : high n q ∈ ratios F h q := by
    refine ⟨_,trial_normal F h e,?_,trial_cost F h e⟩
    rw [history_mass F h e,harmonic_mass]
    have m := multiplicity_pos n
    have a := Nat.pos_of_ne_zero (NeZero.ne n)
    have b := Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have k := zero_lt_one.trans_le (branch_ge n (factor_ge e))
  refine ⟨by rw [low_eq]; exact inv_pos.mpr k, le_csInf ⟨_,t⟩ ?_, csInf_le ⟨0,?_⟩ t⟩
  · rintro _ ⟨u,c,p,rfl⟩
    rw [low_eq,le_div_iff₀ p,inv_mul_le_iff₀ k]
    exact lower_control F h e c
  rintro _ ⟨u,_,p,rfl⟩
  exact div_nonneg (joint_nn F h e u) p.le

open Filter Topology Real

omit [NeZero n] [Fact (2 < n)] [NeZero q] [Fintype B] in
section

variable {N Q : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)] [∀ k, NeZero (Q k)]
variable (growth : Tendsto N atTop atTop)
include growth

omit [∀ k, Fact (2 < N k)] in
theorem period_grows : Tendsto (fun i => (N i).lcm (Q i)) atTop atTop :=
  tendsto_atTop_mono (fun _ => length_ge ..) growth

omit [∀ k, Fact (2 < N k)] in
theorem scaled_high :
    Tendsto (fun i => (N i:ℝ)^2 * ((N i).lcm (Q i):ℝ)^2 * high (N i) (Q i))
      atTop (𝓝 (8*π^2)) := by
  have h := (base_limit.comp (period_grows (Q:=Q) growth)).div (volume_limit.comp growth)
    (by norm_num)
  rw [show 4*π^2/(1/2)=8*π^2 by ring] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have p : (N k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have m := multiplicity_pos (N k)
  simp only [high,Pi.div_apply,Function.comp_apply]
  field_simp

theorem scaled_low :
    Tendsto (fun i => (N i:ℝ)^2 * ((N i).lcm (Q i):ℝ)^2 * low (N i) (Q i))
      atTop (𝓝 (8*π^2)) := by
  have c : Tendsto (fun i => (N i:ℝ) * baseRate ((N i).lcm (Q i))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (correction_limit.comp (period_grows (Q:=Q) growth))
      (fun i => mul_nonneg (Nat.cast_nonneg _) base_pos.le) ?_
    exact fun i => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (length_ge ..)) base_pos.le
  have k := (scaled_high (Q:=Q) growth).div ((tendsto_const_nhds (x:=(1:ℝ))).add c) (by norm_num)
  rw [add_zero,div_one] at k
  refine k.congr' (Eventually.of_forall fun i => ?_)
  rw [Pi.div_apply,mul_div_assoc]; rfl

theorem gap_limit {D : ℕ → Type} [∀ k, Fintype (D k)]
    (A : ∀ i, Board (graph (N i)) (D i)) (b : ∀ i, Program.Field (ZMod (N i)))
    (w : ∀ i, (N i : ZMod (Q i)) ≠ 0) :
    Tendsto (fun i => (N i:ℝ)^2 * ((N i).lcm (Q i):ℝ)^2 * excitation (A i) (b i) (Q i))
      atTop (𝓝 (8*π^2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (scaled_low (Q:=Q) growth) (scaled_high (Q:=Q) growth)
    (fun i => ?_) (fun i => ?_)
  · exact mul_le_mul_of_nonneg_left (estimates (A i) (b i) (w i)).2.1 (by positivity)
  exact mul_le_mul_of_nonneg_left (estimates (A i) (b i) (w i)).2.2 (by positivity)

end

end ClockNetwork.Wall
