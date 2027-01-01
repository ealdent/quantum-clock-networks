import TorusAtlasFields

/-! # Isolating homogeneous shears from the synthesized Fourier series -/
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

open TorusModuli (uniform_probe uniform_scale uniform_add uniform_pair)
open LatticeAtlas (synthesize synthesis synthesis_free atomTT atom_pack)

def frame : Coord →ₗ[ℝ] Tensor R where
  toFun x := uniform x.1 + synthesize x.2
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,uniform_add,map_add]
    abel
  map_smul' r x := by
    simp only [Prod.smul_fst,Prod.smul_snd,uniform_scale,map_smul,smul_add,RingHom.id_apply]

theorem frame_apply (x : Coord) : frame x = uniform x.1 + synthesize x.2 := rfl

theorem frame_free (x : Coord) : Free (frame x) :=
  (Free.of_trig (uniform_probe _).tt).add (synthesis_free _)

theorem Joint.decode {l : State →L[ℝ] Coord} {h : Mat State}
    (hh : Joint l h) {w : State} {x : Coord} (ht : 0 < t)
    (ha : l w = arc t (x.1,lighter x.2)) (hm : ∀ i, |x.1 i| < t)
    (hf : ‖x.2‖ < t) : t • h w = frame x := by
  obtain ⟨F,hF,rfl⟩ := hh
  rw [Pi.add_apply,smul_add,frame_apply]
  congr 1
  · rw [shear,ha,← uniform_scale]
    exact congrArg TorusModuli.uniform (funext fun i => LatticeChart.arc_right ht (hm i))
  refine spread_eq hF w ?_ (synthesis _)
  intro i
  have e : |lighter x.2 i| < t :=
    ((lighter x.2).norm_coe_le_norm i).trans_lt ((lighter_norm _).trans_lt hf)
  change t * (envelope i * Real.sin ((l w).2 i)) = _
  rw [ha]
  change t * (envelope i * Real.sin (Real.arcsin (lighter x.2 i / t))) = _
  rw [mul_left_comm,LatticeChart.arc_right ht e,coefficient]

variable (u : Atlas s c)

theorem Atlas.X_eq (h : Ball s u.t d) : u.X d = frame d.2.1 :=
  u.hsum.decode (w:=param s u.t (weaken d)) h.radius rfl h.x h.old.x

theorem Atlas.K_eq (h : Ball s u.t d) : u.K d = frame d.2.2 :=
  u.ksum.decode (w:=param s u.t (weaken d)) h.radius rfl h.p h.old.p

theorem Atlas.decoded_metric (h : Ball s u.t d) :
    u.q d = Real.exp (2*d.1) • (delta + frame d.2.1) := by
  rw [u.physical_metric,u.X_eq h]

theorem Atlas.decoded_momentum (h : Ball s u.t d) :
    u.P d = Real.exp (-(2*d.1)) • frame d.2.2 + u.Z d := by
  rw [Atlas.P,u.K_eq h]

#print axioms Atlas.decoded_metric
#print axioms Atlas.decoded_momentum
end ADM.Quantum.TorusAtlas
