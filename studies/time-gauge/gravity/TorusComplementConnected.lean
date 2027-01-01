import TorusComplementChart
import TorusSmoothRaw

/-! # Branch continuation for arbitrary connected smooth families

The comparison momentum need only start on the chosen branch. A chart solution
stays a uniform positive distance from the boundary of the branch test.
This gives a clopen argument on any connected parameter space. -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Complementary
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout readout_rapid total total_free synth_wave)
open TensorForm (K K_pos K_ge_one Ray Forward forward_ne shift)
open LatticeGauge (parts strain strain_entry)
open TorusLapse (flatGauge metricRate Cap)
open TorusMetric (drift bend)
variable {s c : ℝ} {d : State} {u : Atlas s c}

open Set
open Smooth (fundamental fold_cell)
open LatticeExact (Vacuum)
open LatticeAtlas (seriesCharge)
variable {Y : Type} [TopologicalSpace Y] {p : Y → Tensor R} {v : Y → State}

/-- Joint continuity of the pointwise fields, with smoothness in space already
part of their type. No differentiability in the parameter is required. -/
def Joint (p : Y → Tensor R) : Prop :=
  ∀ i j, Continuous (fun e : Y × Point => eval e.2 (p e.1 i j))

theorem Joint.scaled (hp : Joint p) (hv : Continuous (fun y => (v y).1)) (c : ℝ) :
    Joint (fun y => ((2/c)*Real.exp (-(v y).1)) • p y) := by
  intro i j
  simp only [Pi.smul_apply,map_smul,smul_eq_mul]
  exact (continuous_const.mul (Real.continuous_exp.comp (hv.comp continuous_fst).neg)).mul (hp i j)

theorem Joint.closed (hp : Joint p) (m : ℝ) :
    IsClosed {y | ∀ x, Cap x (p y) m} := by
  simp only [Cap,setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le (((hp i j).comp (continuous_id.prodMk continuous_const)).abs) continuous_const

theorem Joint.local_cap (hp : Joint p) {y : Y} {m n : ℝ} (hm : m < n)
    (hy : ∀ x, Cap x (p y) m) : ∀ᶠ z in 𝓝 y, ∀ x, Cap x (p z) n := by
  let U := {e : Y × Point | ∀ i j, |eval e.2 (p e.1 i j)| < n}
  have op : IsOpen U := by
    unfold U
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (hp i j).abs continuous_const
  have hs : {y} ×ˢ fundamental ⊆ U := by
    rintro ⟨z,x⟩ ⟨hz,_⟩ i j
    have e : z = y := hz
    subst z
    exact (hy x i j).trans_lt hm
  obtain ⟨a,b,oa,_,ha,hb,hab⟩ := generalized_tube_lemma isCompact_singleton
    (show IsCompact fundamental from isCompact_Icc) op hs
  filter_upwards [oa.mem_nhds (ha (mem_singleton y))] with z hz x i j
  obtain ⟨w,hw,he⟩ := fold_cell x
  rw [← he]
  exact (hab (show (z,w) ∈ a ×ˢ b from ⟨hz,hb hw⟩) i j).le

variable [PreconnectedSpace Y]

/-- The uniform gap rules out leaving a branch along a continuous family. -/
theorem Joint.propagate (hp : Joint p) {y : Y} {m n : ℝ} (hm : m < n)
    (hs : ∀ x, Cap x (p y) n) (hgap : ∀ z, (∀ x, Cap x (p z) n) → ∀ x, Cap x (p z) m) :
    ∀ z x, Cap x (p z) n := by
  have cl : IsClopen {z | ∀ x, Cap x (p z) n} :=
    ⟨hp.closed n,isOpen_iff_mem_nhds.mpr fun z hz => hp.local_cap hm (hgap z hz)⟩
  intro z
  exact (show z ∈ {z | ∀ x, Cap x (p z) n} from by rw [cl.eq_univ ⟨y,hs⟩]; exact mem_univ _)

#print axioms Joint.local_cap
#print axioms Joint.propagate
end ADM.Quantum.TorusAtlas.Complementary
