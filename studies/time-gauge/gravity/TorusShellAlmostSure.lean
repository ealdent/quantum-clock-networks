import TorusShellGap

/-! # At every fixed Planck scale the normalized raw blocks escape almost surely -/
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


theorem idx_inj (j : Fin 2) : Function.Injective (fun i : Site => idx i j) := by
  intro i k h
  exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1

theorem envelope_sq_sum :
    Summable (fun i : Site => LatticeAtlas.envelope (idx i 0)^2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    (LatticeAtlas.budget_sum.comp_injective (idx_inj 0))
  let j := idx i 0
  have hl : 0 ≤ LatticeAtlas.length j := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hk := TensorForm.K_ge_one j
  change LatticeAtlas.envelope j ^ 2 ≤ LatticeAtlas.budget j
  rw [LatticeAtlas.envelope,sq,← Real.exp_add,LatticeAtlas.budget]
  have hh : 1 ≤ 2 * TensorForm.K j ^ 2 := by nlinarith
  exact (Real.exp_le_exp.mpr (by linarith : -(LatticeAtlas.length j + TensorForm.K j) +
      -(LatticeAtlas.length j + TensorForm.K j) ≤ 1 - TensorForm.K j)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le hh)

theorem test_sum {x : ↥neutral} (hx : ‖x‖ = 1) {h R : ℝ}
    (hh : 0 < h) (hR : 0 ≤ R) (d : Site → Plane) :
    Summable (fun i : Site => physical x h (test b ρ d (fun _ => R) {i})) := by
  refine Summable.of_nonneg_of_le (fun _ => physical_nonneg _ _ (test_meas _ _ _ (fun _ => hR) _))
    (fun i => ?_) (envelope_sq_sum.mul_left (R^2/h))
  have hs := husimi_bound b ρ x hx hh d (fun _ => hR) {i}
  rw [Finset.prod_singleton] at hs
  have he := Real.add_one_le_exp (-exponent b h (fun _ => R) i)
  refine hs.trans ((show 1 - Real.exp (-exponent b h (fun _ => R) i) ≤
      exponent b h (fun _ => R) i by linarith).trans ?_)
  rw [exponent,div_mul_eq_div_div,mul_pow]
  exact (div_le_self (by positivity) (one_le_pow₀ (gain_one b i))).trans_eq (by ring)

theorem test_finite {x : ↥neutral} (hx : ‖x‖ = 1) {h R : ℝ}
    (hh : 0 < h) (hR : 0 ≤ R) (d : Site → Plane) :
    ∀ᵐ z ∂sample x h, {i : Site | sqLength (selected b ρ z i - d i) ≤ R^2}.Finite := by
  have ht : (∑' i : Site, sample x h (test b ρ d (fun _ => R) {i})) ≠ ⊤ := by
    simp_rw [sample_apply _ _ (test_meas _ _ _ (fun _ => hR) _)]
    exact (test_sum b ρ hx hh hR d).tsum_ofReal_ne_top
  filter_upwards [ae_finite_setOf_mem ht] with z hz
  exact hz.subset (fun i hi j hj => Finset.mem_singleton.mp hj ▸ hi)

theorem raw_escape {x : ↥neutral} (hx : ‖x‖ = 1) {h : ℝ} (hh : 0 < h)
    (d : Site → Plane) :
    ∀ᵐ z ∂sample x h, Tendsto (fun i : Site => sqLength (selected b ρ z i - d i))
      cofinite atTop := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
    test_finite b ρ hx hh (Nat.cast_nonneg n) d)] with z hz
  refine tendsto_atTop.2 fun A => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.sqrt A)
  have hs : A ≤ (n:ℝ)^2 := (Real.sqrt_le_iff.mp hn.le).2
  exact eventually_cofinite.mpr ((hz n).subset (fun i hi => (le_of_not_ge hi).trans hs))

#print axioms raw_escape


theorem confined_finite {x : ↥neutral} (hx : ‖x‖ = 1) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    ∀ᵐ z ∂sample x h, {i : Site | sqLength ((rawQ b ρ 1 z).2 i) ≤ a^2/4 ∧
      sqLength ((rawP b ρ 1 z).2 i) ≤ a^2/4}.Finite := by
  filter_upwards [test_finite b ρ hx hh (half_pos ha).le 0] with z hz
  refine hz.subset ?_
  intro i hi
  change sqLength (selected b ρ z i - (0:Site → Plane) i) ≤ (a/2)^2
  rw [Pi.zero_apply,sub_zero,show (a/2)^2 = a^2/4 by ring,selected]
  split
  · exact hi.2
  exact hi.1

#print axioms confined_finite

end ADM.Quantum.AntiWick.Infinite.Shell
