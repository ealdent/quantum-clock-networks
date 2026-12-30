import GowdyOperatorCutoff
import GowdyOperatorRate

/-!
# The vacuum fluctuation slope is universal on the dense physical core
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter Finset
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq)

def tailAction (x : test) (i : ℕ) :=
  ∀ F : Form, ∀ c : ℝ, ((atSite i F c).evaluate x).val =
    tracePart F c • x.val.val + (2 * F.pair) • flipAt i x.val.val

theorem action_tail (x : test) : ∀ᶠ i in atTop, tailAction x i := by
  refine test_induction (P := fun v => ∀ᶠ i in atTop, tailAction v i) x
    (fun w => ?_) ?_ ?_ ?_
  · obtain ⟨N,hN⟩ := w.property
    filter_upwards [eventually_ge_atTop N] with i hi
    intro F c
    rw [atSite_packet,vacant_action F c w i (hN i hi),←swap_gen w i (hN i hi),
      map_add,map_smul,map_smul]
    have h := commute_average (flipAt i) (fun θ => rotate_flip θ i) (gen w)
    change tracePart F c • average (gen w) + (2 * F.pair) • average (flipAt i (gen w)) =
      tracePart F c • average (gen w) + (2 * F.pair) • flipAt i (average (gen w))
    rw [h]
  · exact Eventually.of_forall fun i F c => by simp
  · intro u v hu hv
    filter_upwards [hu,hv] with i p q
    intro F c
    simp only [map_add,Submodule.coe_add,p F c,q F c,smul_add]
    abel
  · intro r u hu
    filter_upwards [hu] with i p
    intro F c
    simp only [map_smul,Submodule.coe_smul_of_tower,p F c]
    module

def fluct (s t : ℝ) (N : ℕ) (x : test) :=
  truncate s t N x - ⟪x.val,truncate s t N x⟫_ℂ • x.val

theorem fluct_step (s t : ℝ) (N : ℕ) {x : test} (hx : ‖x.val‖ = 1)
    (he : EmptyAt x N) (ha : tailAction x N) :
    fluct s t (N+1) x = fluct s t N x + (2 * (raw (freq N) s t).pair) • insertPair N x.val := by
  let F := raw (freq N) s t
  let c := counter (freq N) t
  have h : (oscillator s t N).evaluate x =
      tracePart F c • x.val + (2*F.pair) • insertPair N x.val := Subtype.ext (ha F c)
  have hv : ⟪x.val,x.val⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,hx]
    norm_num
  have ho : ⟪x.val,insertPair N x.val⟫_ℂ = 0 := by
    rw [←inner_conj_symm,he.orthogonal,map_zero]
  have ht : truncate s t (N+1) x = truncate s t N x + (oscillator s t N).evaluate x := by
    rw [truncate_apply,truncate_apply,sum_range_succ]
  rw [fluct,ht,h,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
    hv,ho,fluct]
  dsimp only [F]
  module

theorem fluct_variance_step (s t : ℝ) (N : ℕ) {x : test} (hx : ‖x.val‖ = 1)
    (he : EmptyAt x N) (ha : tailAction x N) :
    ‖fluct s t (N+1) x‖^2 = ‖fluct s t N x‖^2 + ‖2 * (raw (freq N) s t).pair‖^2 := by
  have hn : ‖insertPair N x.val‖ = 1 := ((flipAt N).norm_map _).trans hx
  have ho : ⟪insertPair N x.val,fluct s t N x⟫_ℂ = 0 := by
    rw [fluct,inner_sub_right,inner_smul_right,he.orthogonal,mul_zero,sub_zero,
      truncate_apply,inner_sum]
    refine sum_eq_zero fun i hi => ?_
    have hh := (mem_range.mp hi).ne'
    rw [he.amplitude]
    simp [oscillator,atSite,hh,silent_pair]
  rw [fluct_step s t N hx he ha,pythagoras]
  · rw [norm_smul,hn,mul_one]
  · rw [inner_smul_right,←inner_conj_symm,ho,map_zero,mul_zero]

theorem eventual_difference (s t : ℝ) {x : test} (hx : ‖x.val‖ = 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖fluct s t n x‖^2 = vacuumVariance s t n + C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((empty_tail x).and (action_tail x))
  refine ⟨‖fluct s t N x‖^2 - vacuumVariance s t N, eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => ring
  | succ n hn ih =>
    rw [fluct_variance_step s t n hx (hN n hn).1 (hN n hn).2,ih]
    unfold vacuumVariance
    rw [sum_range_succ]
    ring

theorem fluct_rate {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {x : test} (hx : ‖x.val‖ = 1) :
    Tendsto (fun n => ‖fluct s t n x‖^2 / n) atTop (𝓝 (1/(4*t^2))) := by
  obtain ⟨C,hC⟩ := eventual_difference s t hx
  have hc : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (variance_rate hs ht).add hc
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hC] with n hn
  rw [hn,add_div]

#print axioms action_tail
#print axioms fluct_step
#print axioms fluct_variance_step
#print axioms eventual_difference
#print axioms fluct_rate
end ADM.Gowdy.Operator
