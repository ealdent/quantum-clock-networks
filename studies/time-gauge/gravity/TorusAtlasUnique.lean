import TorusAtlasVacuum

/-! # Local uniqueness among individual solutions in the complementary ball -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeChart (free)
open LatticeExact (center)
open LatticeExact (Vacuum)
variable (u : Atlas s c) {A : Tensor R}

theorem Atlas.small (d : State) : Mcost (fun _ : ℝ => u.Z d) (2*u.M) :=
  u.regular.cost.freeze _

theorem Atlas.unique_projected (h : Ball s u.t d) (ha : Complement A)
    (hb : Mcost (fun _ : ℝ => A) (2*u.M))
    (hs : scalarEq (u.core d) ((2/c)*Real.exp (-d.1))
      (Real.exp (-(2*d.1)) • u.K d + A) = 0)
    (hv : ∀ j, vectorEq (u.core d) (Real.exp (-(2*d.1)) • u.K d + A) j = 0) :
    A = u.Z d := by
  have hh : Regular (free ℝ) (fun _ : ℝ => A) (2*u.M) :=
    ⟨hb,fun _ => ha,fun _ _ _ e => e.elim⟩
  let w := param s u.t (weaken d)
  refine congrFun ((u.bounds.freeze w).injective hh (u.regular.freeze w) ?_) 0
  apply Prod.ext
  · funext r
    simp only [system,w,h.relaxed.amount,h.relaxed.momentum]
    exact hs.trans (u.scalar h).symm
  · funext j r
    simp only [system,w,h.relaxed.momentum]
    exact (hv j).trans (u.vector h j).symm

theorem Atlas.vacuum_scalar {P : Tensor R} {hp : Sym P}
    (v : Vacuum c (u.z d) (initial (u.z d) c P hp)) :
    scalarEq (u.core d) ((2/c)*Real.exp (-d.1)) P = 0 := by
  have e := v.energy
  rw [Atlas.z,scaled_energy] at e
  have m := (smul_eq_zero.mp e).resolve_left (Real.exp_pos _).ne'
  rw [initial_energy,sq (pair _ _)] at m
  change (g (u.core d)).w * kin (g (u.core d)).q P P -
      (Real.exp d.1*c/2:ℝ) • pair (g (u.core d)).q P -
      (g (u.core d)).v * (g (u.core d)).ric = 0 at m
  rw [sub_right_comm,sub_eq_zero] at m
  rw [scalarEq,m,smul_smul,show (2/c)*Real.exp (-d.1)*(Real.exp d.1*c/2)=1 by
    rw [Real.exp_neg]; field_simp [u.branch],one_smul,sub_self]

theorem Atlas.vacuum_vector {P : Tensor R} {hp : Sym P}
    (v : Vacuum c (u.z d) (initial (u.z d) c P hp)) (j : I) :
    vectorEq (u.core d) P j = 0 := by
  let F := LatticeLift.flux (g (u.z d)).q P
  have e := v.shift (spike j (F j))
  rw [initial_shift] at e
  have r : dot (spike j (F j)) F = F j * F j := by simp [dot,spike,ite_mul]
  change avg (dot (spike j (F j)) F) = 0 at e
  rw [r] at e
  have l := avg_square _ e
  change LatticeLift.flux (Real.exp (2*d.1) • (g (u.core d)).q) P j = 0 at l
  rw [flux_scale_left] at l
  have hf := (smul_eq_zero.mp l).resolve_left (Real.exp_pos _).ne'
  rw [vectorEq,center,hf,map_zero,zero_smul,sub_zero,smul_zero]

theorem Atlas.unique_vacuum (h : Ball s u.t d) (ha : Complement A)
    (hb : Mcost (fun _ : ℝ => A) (2*u.M)) :
    Vacuum c (u.z d) (initial (u.z d) c (Real.exp (-(2*d.1)) • u.K d + A)
      (sym_plus (sym_scale (u.freeK d).sym _) ha.sym)) ↔ A = u.Z d ∧ u.charge d = 0 := by
  constructor
  · intro v
    have e := u.unique_projected h ha hb (u.vacuum_scalar v) (u.vacuum_vector v)
    subst A
    exact ⟨rfl,(u.vacuum_iff h).mp v⟩
  · rintro ⟨rfl,hq⟩
    exact (u.vacuum_iff h).mpr hq

#print axioms Atlas.unique_projected
#print axioms Atlas.unique_vacuum
end ADM.Quantum.TorusAtlas
