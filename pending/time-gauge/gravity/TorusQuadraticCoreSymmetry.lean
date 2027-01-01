import TorusQuadraticCoreCurrent
import Mathlib.Analysis.PSeries

/-! At most linear growth rules out a nonzero limiting boundary current,
even though the dimensions of the particle shells need not be finite. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}
namespace Essential
variable {m : ℕ} {A : Finset Site} {x' y' : Space}

private theorem no_flux {f u : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L))
    (hu : Summable u) (h : ∀ n, f n ≤ ((n:ℝ)+1) * u n) : L ≤ 0 := by
  by_contra! hl
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_norm_bounded_eventually (hu.div_const (L/2)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hf.eventually (lt_mem_nhds (half_lt_self hl))] with n hn
  rw [Nat.cast_add,Nat.cast_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (half_pos hl),one_mul,mul_comm (u n)]
  exact (le_of_lt hn).trans (h n)

private theorem current_cost {K : Space →L[ℂ] Space} {b : ℝ} (hK : ‖K‖ ≤ b)
    (x y : Space) : ‖⟪x,K y⟫_ℂ‖ ≤ b * (‖x‖^2 + ‖y‖^2) := by
  have h : ‖x‖ * ‖y‖ ≤ ‖x‖^2 + ‖y‖^2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖),sq_nonneg ‖x‖,sq_nonneg ‖y‖]
  refine (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (K.le_of_opNorm_le hK y) (norm_nonneg _)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h ((norm_nonneg _).trans hK)

theorem Weak.symm (hx : Weak s c A t x x') (hy : Weak s c A t y y') :
    ⟪x',y⟫_ℂ = ⟪x,y'⟫_ℂ := by
  obtain ⟨C,hC,h⟩ := core_bound s c A |t|
  let f (n : ℕ) := ‖⟪x',stop (n+1) y⟫_ℂ - ⟪stop (n+1) x,y'⟫_ℂ‖
  have hf : Tendsto f atTop (𝓝 ‖⟪x',y⟫_ℂ - ⟪x,y'⟫_ℂ‖) :=
    ((tendsto_const_nhds.inner ((stop_tendsto y).comp (tendsto_add_atTop_nat 1))).sub
      (((stop_tendsto x).comp (tendsto_add_atTop_nat 1)).inner tendsto_const_nhds)).norm
  have hu := ((((summable_nat_add_iff 1).mpr (shell_summable x)).add (shell_summable y)).add
    (((summable_nat_add_iff 1).mpr (shell_summable y)).add (shell_summable x))).mul_left (5*C)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine no_flux hf hu fun n => ?_
  have hK : ‖core s c A (2*(n+1)+2) t‖ ≤ ((n:ℝ)+1)*(5*C) := by
    refine (h _ _ le_rfl).trans ?_
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hC.le]
  dsimp only [f,Pi.add_apply]
  rw [flux hx hy n]
  refine (norm_sub_le _ _).trans ?_
  rw [core_swap]
  refine (add_le_add (current_cost hK _ _) (current_cost hK _ _)).trans_eq ?_
  ring

#print axioms Weak.symm
end Essential
end ADM.Quantum.Osgood.Quadratic
