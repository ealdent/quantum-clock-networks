import TorusConeMixed

/-! # Three distinct displacements and the normalized occupation matrix -/
noncomputable section
namespace ADM.Quantum.TorusCone
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open Bargmann
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def coupled (M : Multiset ι → ℂ) (x y z : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, conj (x i) * conj (y j) * conj (z k) *
    (weight (↑[i,j,k] : Multiset ι) : ℂ) * M ↑[i,j,k]

variable (M : Multiset ι → ℂ) (x y z w : ι → ℂ)

theorem coupled₁ :
    coupled M (x+w) y z = coupled M x y z + coupled M w y z := by
  simp only [coupled,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem coupled₂ :
    coupled M x (y+w) z = coupled M x y z + coupled M x w z := by
  simp only [coupled,Pi.add_apply,map_add,mul_add,add_mul,Finset.sum_add_distrib]

theorem coupled₃ :
    coupled M x y (z+w) = coupled M x y z + coupled M x y w := by
  simp only [coupled,Pi.add_apply,map_add,mul_add,add_mul,Finset.sum_add_distrib]

theorem coupled_swap : coupled M x y z = coupled M y x z := by
  rw [coupled,coupled,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have he : (↑[i,j,k] : Multiset ι) = ↑[j,i,k] :=
    Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _)
  rw [he,mul_comm (conj (x i)) (conj (y j))]

theorem coupled_end : coupled M x y z = coupled M x z y := by
  rw [coupled,coupled]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (↑[i,j,k] : Multiset ι) = ↑[i,k,j] :=
    Multiset.coe_eq_coe.mpr (List.Perm.cons _ (List.Perm.swap _ _ _))
  rw [he,mul_right_comm (conj (x i)) (conj (y j))]

theorem mix_coupled :
    mix (fun v => ScaleTT.Triple.contraction v M) x y z = 6 * coupled M x y z := by
  change mix (fun v => coupled M v v v) x y z = _
  rw [mix_tri _ (coupled₁ M) (coupled₂ M) (coupled₃ M),six,
    coupled_swap M z y x,coupled_end M y z x,coupled_swap M z x y,
    coupled_swap M y x z,coupled_end M x z y]
  ring

#print axioms mix_coupled

end ADM.Quantum.TorusCone
