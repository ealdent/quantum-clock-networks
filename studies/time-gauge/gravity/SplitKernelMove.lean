import SplitKernelMoveBase

/-! Exact constant-shift identities on arbitrary raw lattice data. -/
noncomputable section
namespace ADM.Split.KernelMove
open SplitLimit TorusSpace Finset SplitADM
open EvenNode (directed)
open Repeat (Raw Cell e0)
open Transport (Stencil generator)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {ι : Type} {n : ℕ}

open Three (metricAt)
open Repeat (read read_p read_total read_mul read_add read_half read_diff read_move
  read_letter read_coeff momentumAt)
open EvenNode (movedDBy)

private theorem movedD_read (z : Raw n) (o : Near) (x : Cell n) (i j : I) :
    read z x (movedDBy o 0 i j) =
      T n o (D0 n (fun y => metricAt z y i j)) x := by
  change _ = (2 * r1.h n)⁻¹ *
    (metricAt z (x + rot n (o.steps n) + rot n (arm 0 r1 n)) i j -
     metricAt z (x + rot n (o.steps n) + rot n (-arm 0 r1 n)) i j)
  simp only [movedDBy, symField, read_mul, read_half, read_add, read_move, read_diff,
    read_letter, metricAt]
  ring

theorem directed_site (z : Raw n) (o : Near) (x : Cell n) :
    read z x (directed o e0) =
      ∑ i, ∑ j, momentumAt z x i j * T n o (D0 n (fun y => metricAt z y i j)) x := by
  have ev (y : Cell n) (k : I) : eval (node n y) (e0 k) = if k = 0 then 1 else 0 := by
    by_cases h : k = 0 <;> simp [e0, h]
  simp only [directed, pairE, read_total, read_mul, read_add, read_p, read_diff, read_coeff,
    ev, sub_self, mul_zero, add_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte, movedD_read]

theorem directed_grid (n : ℕ) (o : Near) :
    (directed o e0).grid n = generator ((T n o).comp (D0 n)) := by
  funext z
  exact congrArg (mean n) (funext (directed_site z o))

private def generatorAt (z : Raw n) : Stencil n →ₗ[ℝ] ℝ where
  toFun A := generator A z
  map_add' A C := by
    rw [generator, generator, generator, ← map_add]
    refine congrArg (mean n) (funext fun x => ?_)
    simp only [LinearMap.add_apply, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r A := by
    rw [RingHom.id_apply, generator, generator, ← map_smul]
    refine congrArg (mean n) (funext fun x => ?_)
    simp only [LinearMap.smul_apply, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

theorem generator_L (z : Raw n) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) :
    generator (L n S w o) z =
      ∑ i ∈ S, w i * generator ((T n (o i)).comp (D0 n)) z := by
  change generatorAt z (L n S w o) = _
  simp only [L, map_sum, map_smul, smul_eq_mul]
  rfl

theorem kernel_grid (n : ℕ) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) :
    (AllKernel.kernel S w o e0).grid n = generator (L n S w o) := by
  funext z
  simp only [AllKernel.kernel_grid, directed_grid, generator_L]

theorem T_origin (n : ℕ) : T n PointDD.origin = LinearMap.id := by
  apply LinearMap.ext
  intro f
  funext x
  exact congrArg f (PointDD.origin_site x)

theorem local_grid (n : ℕ) : (PointDD.localShift e0).grid n = generator (D0 n) := by
  rw [PointDD.localShift, directed_grid, T_origin]
  rfl

theorem neg_D0_one (n : ℕ) : (-D0 n) 1 = 0 := by
  rw [LinearMap.neg_apply, D0_one, neg_zero]

#print axioms directed_site
#print axioms directed_grid
#print axioms generator_L
#print axioms kernel_grid
#print axioms T_origin
#print axioms local_grid
#print axioms neg_D0_one

end ADM.Split.KernelMove
