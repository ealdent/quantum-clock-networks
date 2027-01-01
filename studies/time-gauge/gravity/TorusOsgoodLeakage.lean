import TorusOsgoodRemainder
import TorusOsgoodUnits

/-! # Leakage into higher Gaussian levels on arbitrary occupied spectator inputs -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 750000
variable {κ ι : Type} {e : ι ↪ κ}

open AntiWick.Infinite (analyze operator_inner operator_norm operator_selfAdjoint AllMode neutral)
variable [DecidableEq κ]

variable [DecidableEq ι] [Fintype ι]

omit [DecidableEq κ] in
theorem residual_first (F : Symbol2 ι) (x : Fock ι) :
    expect F.toProbe.deficiency x ≤ meanSq x (firstCost Finset.univ F) := by
  have h := (gauss_sum (F.env.mult x) (F.env.mult x)).sub (ground_pair F F x x)
  rw [Probe.cross] at h
  unfold expect Probe.deficiency
  rw [ContinuousLinearMap.sub_apply,inner_sub_right]
  refine hasSum_le (fun r => ?_) (Complex.reCLM.hasSum h) (first_sum Finset.univ F x)
  change (overlap F F x x r - (if r.1 = 0 then overlap F F x x r else 0)).re ≤ _
  rw [count_full]
  by_cases hr : r.1 = 0
  · simp [hr]
  rw [if_neg hr,sub_zero,overlap]
  change RCLike.re ⟪F.env.level r x,F.env.level r x⟫_ℂ ≤ _
  rw [inner_self_eq_norm_sq]
  have hp : 1 ≤ r.1.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hr)
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hp)

theorem tower_residual {F : Symbol2 ι} {G : Probe κ} (e : ι ↪ κ)
    (hl : ∀ z, G.value z = F.value (z ∘ e)) {C : ℝ}
    (h : ∀ z, firstCost Finset.univ F z ≤ C) (x : Fock κ) :
    ‖G.residual x‖^2 ≤ C * ‖x‖^2 := by
  have hm : Spectator e F.op G.op := by
    rw [Probe.same (G:=F.toProbe.extend e) hl]
    exact spectator_extend _ _
  have hp : Spectator e (F.toProbe.product F.toProbe).op (G.product G).op := by
    have hq (z : κ → ℂ) :
        (G.product G).value z = ((F.toProbe.product F.toProbe).extend e).value z :=
      congrArg₂ (· * ·) (hl z) (hl z)
    rw [Probe.same hq]
    exact spectator_extend _ _
  rw [Probe.residual_sq]
  refine hasSum_le (fun r => ?_) ((hp.sub (hm.mul hm)).forms x) ((slice_norm e x).mul_left C)
  exact (residual_first F _).trans (meanSq_bound (first_sq Finset.univ F _).1 h)

omit [DecidableEq κ] in
theorem first_dilate {G : Probe ι} (hg : BddTwo G) {d : ℝ} (hd : 0 ≤ d) (z : ι → ℂ) :
    firstCost Finset.univ (hg.dilate hd).symbol z ≤
      d^2 * ∑ i, (hg.symbol.grad i).cap ^ 2 := by
  rw [firstCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [grad_units hg hd,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((hg.symbol.grad i).bounded _) 2) (sq_nonneg _)

#print axioms tower_residual
#print axioms first_dilate
end ADM.Quantum.Osgood
