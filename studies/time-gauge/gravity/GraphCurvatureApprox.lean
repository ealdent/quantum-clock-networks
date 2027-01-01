import GraphKinematicsDominated
import GraphKinematicsInfinitesimal

/-! # Local approximants for a curvature multiplier

The estimates here are for values, potential products and derivatives against
each fixed test. Only the localized case gives control of the graph norm.
-/
noncomputable section
namespace ADM.GraphKinematics.Curvature
open Filter MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An error of order (n+1)⁻¹ controlled by a square-integrable observation. -/
def Rate (u : ℕ → Lp ℂ 2 μ) (x : Lp ℂ 2 μ) : Prop :=
  ∃ B : Ω → ℝ, MemLp B 2 μ ∧ ∀ n : ℕ, ∀ᵐ ω ∂μ,
    ‖u n ω - x ω‖ ≤ B ω / ((n:ℝ) + 1)

theorem Rate.limit {u : ℕ → Lp ℂ 2 μ} {x : Lp ℂ 2 μ} (h : Rate u x) :
    Tendsto u atTop (𝓝 x) := by
  obtain ⟨B,hB,h⟩ := h
  have he (n : ℕ) : ∀ᵐ ω ∂μ, ‖(u n - x) ω‖ ≤ B ω / ((n:ℝ) + 1) := by
    filter_upwards [h n,Lp.coeFn_sub (u n) x] with ω hw hs
    rw [hs]
    exact hw
  suffices Tendsto (fun n => u n - x) atTop (𝓝 0) by simpa using this.add_const x
  apply Mode.small hB
  · intro n
    filter_upwards [he n] with ω hw
    have hp : 0 ≤ B ω := by
      simpa using (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp ((norm_nonneg _).trans hw)
    exact hw.trans (div_le_self hp (by simp))
  filter_upwards [ae_all_iff.mpr he] with ω hw
  apply squeeze_zero_norm hw
  simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (B ω)

variable {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {q : Tensor D} {W : s.Potential} {H : s.Operator}
    {x y : Lp ℂ 2 μ} {d : D → Lp ℂ 2 μ}

/-- For the graph law, S consists of local averages supported in {M ≠ 0}.
No spatial derivative of a smearing kernel is bounded uniformly in n. -/
structure Sampling (s : Positions D (Lp ℂ 2 μ)) (q : Tensor D) (W : s.Potential)
    (x y : Lp ℂ 2 μ) (d : D → Lp ℂ 2 μ) where
  S : Set D
  f : ℕ → D
  localizes : ∀ n, f n ∈ Algebra.adjoin ℂ S
  real : ∀ n, star (f n) = f n
  value : Rate (fun n => s.J (f n)) x
  potential : Rate (fun n => W.V (f n)) y
  gradient : ∀ b, Rate (fun n => s.J (q.G (f n) b)) (d b)

namespace Sampling
variable (u : Sampling s q W x y d)

def variation : s.Variation q W x d where
  f := u.f
  real := u.real
  value := u.value.limit
  y := y
  potential := u.potential.limit
  gradient := fun b => (u.gradient b).limit

/-- When the kinetic lapse vanishes on the smearing region, every
polynomial in the smeared observations has zero kinetic action. -/
theorem silent (hz : ∀ a ∈ u.S, ∀ b, q.G a b = 0) {a : D}
    (h : a ∈ Algebra.adjoin ℂ u.S) (b : D) : q.G a b = 0 := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact hz a ha b
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,q.zero_const,smul_zero]
  | add a c _ _ ha hc => rw [map_add,LinearMap.add_apply,ha,hc,add_zero]
  | mul a c _ _ ha hc => rw [q.prod,ha,hc,mul_zero,mul_zero,add_zero]

theorem action (h : s.Develops q W H) (hz : ∀ a ∈ u.S, ∀ b, q.G a b = 0) (n : ℕ) :
    H (s.insertion (u.f n)) = W.V (u.f n) := by
  apply s.toTests.ext
  intro b
  rw [Positions.Develops.eval s q W h,u.real,u.silent hz (u.localizes n),map_zero,zero_add]

theorem graph (h : s.Develops q W H) (hz : ∀ a ∈ u.S, ∀ b, q.G a b = 0) :
    (x,y) ∈ s.closedGraph H := by
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n => (s.J (u.f n),W.V (u.f n)),fun n => ?_,
    u.value.limit.prodMk_nhds u.potential.limit⟩
  exact ⟨s.insertion (u.f n),Prod.ext rfl (u.action h hz n)⟩

end Sampling
#print axioms Rate.limit
#print axioms Sampling.variation
#print axioms Sampling.silent
#print axioms Sampling.action
#print axioms Sampling.graph
end ADM.GraphKinematics.Curvature
