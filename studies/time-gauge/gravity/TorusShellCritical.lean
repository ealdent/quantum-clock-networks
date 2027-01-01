import TorusShellGrid

/-! # The critical and supercritical obstruction, uniform over states and frames -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


def Critical (h n C : ℝ) : Prop := Real.log (1/h) / 2 - C ≤ n

def rate (C R : ℝ) := 1 - Real.exp (-(R^2 * Real.exp (2*(C+2))))

def boundAt (C R n : ℝ) := rate C R ^ (⌊n/8⌋₊ ^ 2)

theorem rate_nonneg (C R : ℝ) : 0 ≤ rate C R :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem rate_lt (C R : ℝ) : rate C R < 1 := sub_lt_self _ (Real.exp_pos _)

theorem boundAt_limit (C R : ℝ) : Tendsto (boundAt C R) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nonneg C R) (rate_lt C R)).comp
    ((tendsto_pow_atTop (α:=ℕ) (by decide : 2 ≠ 0)).comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 8))))

theorem exponent_le {h n C : ℝ} (hh : 0 < h) (hn : Critical h n C) {i : Site}
    (hi : n - 2 < cost i) (R : ℝ) :
    exponent b h (fun _ => R) i ≤ R^2 * Real.exp (2*(C+2)) := by
  have he : LatticeAtlas.envelope (idx i 0)^2 / h ≤ Real.exp (2*(C+2)) := by
    rw [envelope_eq,show (Real.exp (-cost i))^2 / h =
        Real.exp (-cost i) * Real.exp (-cost i) * Real.exp (Real.log (1/h)) by
          rw [Real.exp_log (by positivity)]; ring,
      ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    unfold Critical at hn
    linarith
  have hg := LatticeAtlas.envelope_pos (idx i 0)
  have heq : exponent b h (fun _ => R) i =
      (R^2 * (LatticeAtlas.envelope (idx i 0)^2 / h)) / gain b i ^ 2 := by
    rw [exponent]; ring
  rw [heq]
  exact (div_le_self (by positivity) (one_le_pow₀ (gain_one b i))).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg R))

theorem factor_le {h n C : ℝ} (hh : 0 < h) (hn : Critical h n C) {i : Site}
    (hi : n - 2 < cost i) (R : ℝ) :
    1 - Real.exp (-exponent b h (fun _ => R) i) ≤ rate C R :=
  sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (exponent_le b hh hn hi R))) _

/-- One time slice. The event can require additional tests on all five shears. -/
theorem critical (x : ↥neutral) (hx : ‖x‖ = 1) {h n C R : ℝ} (hh : 0 < h)
    (hn : Critical h n C) (hR : 0 ≤ R) (d : Site → Plane)
    {E : Set Labels} (he : MeasurableSet E)
    (hraw : ∀ z ∈ E, ∀ i, n - 2 < cost i → cost i ≤ n →
      sqLength (selected b ρ z i - d i) ≤ R^2) :
    physical x h E ≤ boundAt C R n := by
  obtain ⟨T,ht,hs⟩ := outer n
  have hsub : E ⊆ test b ρ d (fun _ => R) T := fun z hz i hi =>
    hraw z hz i (hs i hi).1 (hs i hi).2
  refine (physical_mono x h he (test_meas b ρ d (fun _ => hR) T) hsub).trans
    ((husimi_bound b ρ x hx hh d (fun _ => hR) T).trans ?_)
  rw [boundAt,← ht,← Finset.prod_const]
  refine Finset.prod_le_prod (fun i _ => ?_) (fun i hi => factor_le b hh hn (hs i hi).1 R)
  rw [exponent_eq b hh]
  exact factor_nonneg _

theorem critical_tendsto_atTop {n : ℝ → ℝ} {C : ℝ}
    (hn : ∀ᶠ h in 𝓝[>] (0:ℝ), Critical h (n h) C) :
    Tendsto n (𝓝[>] 0) atTop := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [hn,hlog.eventually (eventually_ge_atTop (2*(A+C)))] with h hh ht
  change 2*(A+C) ≤ Real.log h⁻¹ at ht
  rw [Critical,one_div] at hh
  linarith

/-- The same bound holds even with state, frame and event all chosen after h. -/
theorem critical_uniform {n : ℝ → ℝ} {C : ℝ}
    (hn : ∀ᶠ h in 𝓝[>] (0:ℝ), Critical h (n h) C)
    {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
      (x : ↥neutral), ‖x‖ = 1 → ∀ (d : Site → Plane) (E : Set Labels),
        MeasurableSet E →
        (∀ z ∈ E, ∀ i, n h - 2 < cost i → cost i ≤ n h →
          sqLength (selected b ρ z i - d i) ≤ R^2) → physical x h E < ε := by
  have hl := (boundAt_limit C R).comp (critical_tendsto_atTop hn)
  filter_upwards [self_mem_nhdsWithin,hn,hl.eventually (gt_mem_nhds hε)] with h hh hnh ht
  intro b ρ x hx d E he hr
  exact (critical b ρ x hx hh hnh hR d he hr).trans_lt ht

#print axioms critical
#print axioms critical_uniform

end ADM.Quantum.AntiWick.Infinite.Shell
