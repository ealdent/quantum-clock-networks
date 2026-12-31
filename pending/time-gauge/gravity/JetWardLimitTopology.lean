import JetWardLimitMask

/-! # From a common finite jet bound to the growth used by the diagonal argument -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter Set
open scoped ContDiff Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1600000

variable {ι : Type}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

/-- All cutoffs are bounded on the same product of jet balls. -/
def Equibounded (T : Net ι E) : Prop :=
  ∃ m : ℕ, ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ f : ι → R, (∀ i, Jets m δ (f i)) →
    ∀ n, ‖T n f‖ ≤ B

/-- Smooth-test regularity for each cutoff separately. Only one smearing
varies, with all other smears fixed. Only weak matrix elements are tested. -/
def Regular [DecidableEq ι] (T : Net ι E) : Prop :=
  ∀ (n : ℕ) (f : ι → R) (i : ι) (v : E n) (ε : ℝ), 0 < ε →
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ g : R, Jets m δ g →
      |⟪v,T n (Function.update f i g)⟫_ℝ| < ε

/-- A still weaker input for the uniform boundedness argument. -/
def Lower [DecidableEq ι] (T : Net ι E) : Prop :=
  ∀ (n : ℕ) (f : ι → R) (i : ι) (u : R) (C : ℝ),
    C < ‖T n (Function.update f i u)‖ →
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ g : R, Jets m δ (g-u) →
      C < ‖T n (Function.update f i g)‖

theorem Regular.lower [DecidableEq ι] (hr : Regular T) : Lower T := by
  intro n f i u C hC
  by_cases h : C < 0
  · exact ⟨0,1,one_pos,fun g _ => h.trans_le (norm_nonneg _)⟩
  let v := T n (Function.update f i u)
  have hv : 0 < ‖v‖ := lt_of_le_of_lt (le_of_not_gt h) hC
  obtain ⟨m,δ,hδ,hr⟩ := hr n f i v (‖v‖ * (‖v‖-C)) (mul_pos hv (sub_pos.mpr hC))
  refine ⟨m,δ,hδ,fun g hg => ?_⟩
  have hq := (abs_lt.mp (hr (g-u) hg)).1
  rw [MultilinearMap.map_update_sub,inner_sub_right] at hq
  change -(‖v‖ * (‖v‖ - C)) < ⟪v,T n (Function.update f i g)⟫_ℝ - ⟪v,v⟫_ℝ at hq
  rw [real_inner_self_eq_norm_sq] at hq
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le
    (show ‖v‖ * C < ⟪v,T n (Function.update f i g)⟫_ℝ by linarith)
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _))) hv.le

theorem Equibounded.growth [Fintype ι] (he : Equibounded T) : Growth T := by
  obtain ⟨m,δ,B,hδ,hb,hh⟩ := he
  refine ⟨m * Fintype.card ι, fun h _ p f => ?_⟩
  choose C hc hC using fun i => (p i).narrow m h (f i)
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hc i
  let D := (1 + ∑ i, C i)/δ
  have hd : 0 < D := div_pos (by positivity) hδ
  refine ⟨D^(Fintype.card ι) * B, by positivity, fun N j hn n => ?_⟩
  let v := mask p (zoom h N j) * f
  let r := D * (N:ℝ)^m
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hr : 0 < r := mul_pos hd (pow_pos hN m)
  have hsmall (i : ι) : Jets m δ (r⁻¹ • v i) := by
    intro k hk x
    rw [jet_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr]
    apply (hC i N j hn k hk x).trans
    have hle : C i ≤ 1 + ∑ i, C i := le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (fun k _ => hc k) (Finset.mem_univ i))
    convert mul_le_mul_of_nonneg_right hle (pow_nonneg hN.le m) using 1
    dsimp [r,D]
    field_simp
  have hrw : T n v = r^(Fintype.card ι) • T n (fun i => r⁻¹ • v i) := by
    have ht := (T n).map_smul_univ (fun _ => r) (fun i => r⁻¹ • v i)
    simpa only [smul_inv_smul₀ hr.ne',Finset.prod_const,Finset.card_univ] using ht
  change ‖T n v‖ ≤ _
  rw [hrw,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr _)]
  apply (mul_le_mul_of_nonneg_left (hh _ hsmall n) (pow_nonneg hr.le _)).trans
  exact le_of_eq (by dsimp [r]; rw [mul_pow,pow_mul]; ring)

#print axioms Regular.lower
#print axioms Equibounded.growth
end ADM.Quantum.JetWard.Regulated
