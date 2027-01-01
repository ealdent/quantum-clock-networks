import SplitSqueezeSharp
import SplitFlatExit

/-! # Any strong limit forces the separated curvature cost to disappear -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open scoped InnerProductSpace

theorem u_kinetic (hn : 20 ≤ n) (d : ℝ) :
    ⟪u n,Finite.embed (value n d kinetic)⟫_ℂ = 0 := by
  exact (mul_eq_zero.mp (u_common n _ 0 (packet_kinetic hn d))).resolve_left
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (count_pos n)).ne')

theorem u_squeezed (hn : 20 ≤ n) (d r : ℝ) (c : ℂ) :
    ⟪u n,Finite.embed (state n d r - c • (1:Repeat.State))⟫_ℂ =
      ((prefactor * cost n d : ℝ) : ℂ) := by
  change _ = ((3 / (128 * Real.pi ^ 2) * (d ^ 2 * Real.sqrt (count n) *
    ((n+1 : ℕ) : ℝ)^2) : ℝ) : ℂ)
  rw [←u_response hn d c,split,unweighted]
  simp only [map_sub,map_add,map_smul,inner_sub_right,inner_add_right,inner_smul_right,
    u_kinetic hn,mul_zero]

variable {α : Type} {l : Filter α} {s : α → ℕ} {d r : α → ℝ} {c : α → ℂ}

theorem exitQ (hs : Tendsto s l atTop) {z : Finite.Space}
    (h : Tendsto (fun j => Finite.embed
      (state (s j) (d j) (r j) - c j • (1 : Repeat.State))) l (𝓝 z)) :
    Tendsto (fun j => cost (s j) (d j)) l (𝓝 0) := by
  have hr := (Complex.continuous_re.tendsto _).comp (u_moving hs h)
  rw [Complex.zero_re] at hr
  have k := hr.div_const prefactor
  rw [zero_div] at k
  refine k.congr' ?_
  filter_upwards [hs.eventually (eventually_ge_atTop 20)] with j hj
  rw [Function.comp_apply,u_squeezed hj,Complex.ofReal_re,mul_div_cancel_left₀ _ prefactor_pos.ne']

#print axioms u_kinetic
#print axioms u_squeezed
#print axioms exitQ

end ADM.Split.Squeeze
