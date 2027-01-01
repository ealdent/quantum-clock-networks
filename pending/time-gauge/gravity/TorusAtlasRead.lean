import TorusAtlasFrame

/-! # Recovering every coordinate and the two independent pieces of the pairing -/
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

open LatticeAtlas (synthesize synthesis atomTT atom_pack atom_free)
open TorusModuli (uniform_probe uniform_pair)

theorem mean_vector (x : Hom) (i : Index) :
    pairing (packT (uniform x)) (TensorForm.vector i) = 0 := by
  rw [← atom_pack,field_pair]
  have e (a b : I) : avg (uniform x a b * atomTT i a b) = 0 := by
    rw [(uniform_probe x).fixed,smul_mul_assoc,one_mul,map_smul]
    change _ • avg (LatticeTT.pol i.1.val i.2.1 a b •
      LocalHessian.sine i.1.val (TensorForm.shift i.2.2)) = _
    rw [map_smul,mean_sine (TensorForm.forward_ne i.1.property),smul_zero,smul_zero]
  simp only [pair,map_sum,e,Finset.sum_const_zero]

theorem mean_zero (x : Hom) (p : Sequence) :
    avg (pair (uniform x) (synthesize p)) = 0 := by
  have e := (synthesis p).weak (uniform x)
  rw [← field_pair,← e.tsum_eq]
  simp only [mean_vector,mul_zero,tsum_zero]

def coordPair (p x : Coord) :=
  (∑ i, p.1 i * x.1 i) + LatticeAtlas.modePair p.2 x.2

theorem frame_pair (p x : Coord) : avg (pair (frame p) (frame x)) = coordPair p x := by
  rw [frame_apply,frame_apply,add_pair,pair_add,pair_add,map_add,map_add,map_add,uniform_pair,
    mean_zero,pair_comm (synthesize p.2) (uniform x.1),mean_zero,add_zero,zero_add,
    coordPair,LatticeAtlas.modePair,(LatticeAtlas.mode_sum _ _).tsum_eq]

theorem frame_read (x : Coord) (i : Index) :
    pairing (TensorForm.vector i) (packT (frame x)) = coefficient x.2 i := by
  rw [frame_apply,map_add,map_add,HJ.Sample.pair_symm (TensorForm.vector i),mean_vector,
    zero_add,(synthesis _).read i]

theorem frame_hom (x : Coord) (i : Fin 5) :
    avg (pair (TorusModuli.basis i) (frame x)) = x.1 i := by
  rw [frame_apply,pair_add,map_add,TorusModuli.basis,mean_zero,add_zero]
  simp [uniform_pair,Pi.single_apply]

variable (u : Atlas s c)

theorem Atlas.readP (h : Ball s u.t d) (i : Index) :
    pairing (TensorForm.vector i) (packT (u.P d)) = Real.exp (-(2*d.1)) * coefficient d.2.2.2 i := by
  have e := atom_free i
  have z : pairing (TensorForm.vector i) (packT (u.Z d)) = 0 := by
    rw [← atom_pack,field_pair]
    exact (u.complement d).cut _ e.sym e.trace e.div
  rw [u.decoded_momentum h,map_add,map_add,map_smul,map_smul,z,add_zero,frame_read,smul_eq_mul]

theorem Atlas.readHom (h : Ball s u.t d) (i : Fin 5) :
    avg (pair (TorusModuli.basis i) (u.P d)) = Real.exp (-(2*d.1)) * d.2.2.1 i := by
  have e := (uniform_probe (Pi.single i 1)).tt
  have z : avg (pair (TorusModuli.basis i) (u.Z d)) = 0 :=
    (u.complement d).cut _ e.sym e.trace e.div
  rw [u.decoded_momentum h,pair_add,pair_rate,map_add,map_smul,z,add_zero,frame_hom,smul_eq_mul]

#print axioms frame_pair
#print axioms Atlas.readP
#print axioms Atlas.readHom
end ADM.Quantum.TorusAtlas
