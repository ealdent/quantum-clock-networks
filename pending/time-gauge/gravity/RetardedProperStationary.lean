import RetardedProperExamples
import RetardedProperQuartic
import RetardedInvisible

/-! # The first metric correction cannot be predicted from stationary readings -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


open GravStationary Filter
open scoped Topology

def properTest (u : Interaction) (z : Q) (f k : R) : Test u :=
  liftedWord u (sigma z) (sigma z) (sigma z) f k

theorem properTest_val (u : Interaction) (z : Q) (f k : R) :
    (properTest u z f k).val.val z = proper u 0 z f k := by
  rw [properTest,liftedWord_val,proper]

theorem properTest_zero (u : Interaction) (h : Stationary.Critical u)
    (z : Q) (f k : R) (w : ℝ) :
    surface u h w (properTest u z f k) = 0 := by
  rw [properTest,liftedWord,follow_zero]

theorem properTest_universal (u : Interaction) (h : Stationary.Critical u)
    (z : Q) (f k : R) : universal u h (properTest u z f k) = 0 := by
  apply (universal_zero_iff u h _).mpr
  intro w
  rw [physical_at,properTest_zero,map_zero]

theorem properTest_mem (u : Interaction) (h : Stationary.Critical u)
    (z : Q) (f k : R) : properTest u z f k ∈ constraints u h := by
  rw [constraints_eq,LinearMap.mem_ker,properTest_universal]

/-- An explicit family of constraint images whose evaluations approach m². -/
theorem critical_limit (m c : ℝ) (z : Q) :
    (∀ t, properTest (.quartic m c) (path z t) 1 1 ∈
      constraints _ (Stationary.quartic_critical m c)) ∧
    Tendsto (fun t => (properTest (.quartic m c) (path z t) 1 1).val.val (path z t))
      atTop (𝓝 ((m^2 : ℝ) : ℂ)) := by
  refine ⟨fun _ => properTest_mem _ _ _ _ _,?_⟩
  simpa only [properTest_val,one_mul,avg_one,mul_zero,zero_div,sub_zero,mul_one] using
    quartic_limit m c 0 z 1 1

/-- Complete history of the prescribed half-lapse, scalar field, integrated
Chern–Simons value and all quotient classes of the proper tests. -/
abbrev History := ℝ → R × R × ℝ × (R → R → Bivariate)

def history (u : Interaction) (h : Stationary.Critical u) (z : Q) : History :=
  fun t => (sigma (path z t), phi (path z t), theta (path z t),
    fun f k => universal u h (properTest u (path z t) f k))

theorem history_eq (u : Interaction) (h : Stationary.Critical u)
    {p : R} {z y : Q} (hz : Slice p z) (hy : Slice p y) :
    history u h z = history u h y := by
  funext t
  simp only [history,(hz.profile t).1,(hz.profile t).2.1,(hz.profile t).2.2,
    (hy.profile t).1,(hy.profile t).2.1,(hy.profile t).2.2,properTest_universal]

/-- Even a nonlinear reconstruction given the complete specified history
cannot match all responses to smaller error than the first metric order.
The comparison fixes the initial scalar, Chern–Simons value and volume density. -/
theorem no_history_predictor (u : Interaction) (h : Stationary.Critical u) (p : R) :
    ¬ ∃ F : History → R → R → ℝ → ℝ, ∀ z, Slice p z → ∀ f k,
      Tendsto (fun t => Real.exp (4/3*t) *
        ((proper u 0 (path z t) f k).re - F (history u h z) f k t)) atTop (𝓝 0) := by
  rintro ⟨F,hF⟩
  obtain ⟨z,y,hz,hy,hne⟩ := distinct_slice p
  apply hne
  apply Agree.metric (u := u) (Λ := 0)
  intro f k
  have l := (hF z hz f k).sub (hF y hy f k)
  rw [history_eq u h hz hy,sub_zero] at l
  apply l.congr
  intro t
  ring

#print axioms properTest_mem
#print axioms critical_limit
#print axioms no_history_predictor
end ADM.Quantum.Retarded
