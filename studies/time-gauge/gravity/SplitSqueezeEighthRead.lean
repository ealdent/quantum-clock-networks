import SplitSqueezeEighthMixed
import SplitCoherent
import SplitSemiScaleSupport

/-! # Local polynomial evaluators bound the eighth-degree component from below -/
noncomputable section
namespace ADM.Split.Squeeze.Eighth
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}
open scoped InnerProductSpace

open Coherent

def pure (n : ℕ) : Repeat.State := (grid n potential).wick (Fock n) 1

theorem pure_degree (n : ℕ) : (grid n potential).On (fun l => l.length = 8) :=
  Block.On.scale _ (Block.on_collect _ (fun x _ => Semi.potential_length n x))

theorem pure_cold (n : ℕ) : (grid n potential).On cold :=
  Block.On.scale _ (Block.on_collect _ (fun x _ => potential_cold x))

def total (n : ℕ) (a b : ℝ) : ℝ :=
  ∑ x : Cell n, (grid n potential).eval (data x a b)

def leading (n : ℕ) := (Nat.factorial 8:ℝ) * (count n/2)^8

def bound := energyConst 3 8 * capMass^8

theorem bound_pos : 0 < bound := mul_pos (energyConst_pos _ _) (pow_pos capMass_pos _)

theorem read_total (n : ℕ) (a b : ℝ) :
    ⟪Finite.embed (∑ x : Cell n, (power (data x a b) 8).wick (Fock n) 1),
      Finite.embed (pure n)⟫_ℂ = ((leading n * total n a b : ℝ) : ℂ) := by
  rw [map_sum,sum_inner,total,Finset.mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finite.realizes.inner]
  exact reproduces _ (data_positional x a b) 8 _ (pure_degree n) (pure_cold n)

theorem total_bound (n : ℕ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |leading n * total n a b| ≤ bound * Real.sqrt (count n)^9 * ‖Finite.embed (pure n)‖ := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,←read_total]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (power_sum_norm (by decide : 0 < 8) (fun x : Cell n => data x a b)
    (fun x => data_mass x ha hb) (fun x => data_inside x a b)).trans_eq (by unfold bound; ring)

#print axioms pure_degree
#print axioms pure_cold
#print axioms bound_pos
#print axioms read_total
#print axioms total_bound

end ADM.Split.Squeeze.Eighth
