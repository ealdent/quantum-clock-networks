import TorusComplementChart

/-! # Metric gauge and TT measurements of an arbitrary ADM state -/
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

open LatticeExact (Vacuum)
open LatticeAtlas (seriesCharge)
variable {z : Q} {w : ADM.State R}

def metricPart (r : ℝ) (z : Q) : Tensor R := Real.exp (-(2*r)) • (g z).q - delta

def shiftedP (c : ℝ) (z : Q) (w : ADM.State R) : Tensor R :=
  w.P - c • (volumeCovector z 1).1

/-- Gauge and coordinate measurements. All momenta refer to the translation
by the volume covector, even away from the reference configuration. -/
structure Slice (c : ℝ) (d : State) (z : Q) (w : ADM.State R) : Prop where
  gauge : Free (metricPart d.1 z)
  shear : ∀ j, avg (pair (TorusModuli.basis j) (metricPart d.1 z)) = d.2.1.1 j
  wave : ∀ i, avg (pair (atomTT i) (metricPart d.1 z)) = coefficient d.2.1.2 i
  momentum : Reads d (shiftedP c z w)

theorem shifted_sym (c : ℝ) (z : Q) (w : ADM.State R) : Sym (shiftedP c z w) := by
  intro i j
  simp only [shiftedP,Pi.sub_apply,Pi.smul_apply,w.sym i j,volume_symmetric z 1 i j]

theorem shifted_initial (z : Q) (c : ℝ) {P : Tensor R} (hp : Sym P) :
    shiftedP c z (initial z c P hp) = P := by
  rw [shiftedP,initial]
  exact add_sub_cancel_left _ _

theorem initial_shifted (hw : Vacuum c z w) :
    initial z c (shiftedP c z w) (shifted_sym c z w) = w := by
  obtain ⟨P,hp,φ,ρ,V,W⟩ := w
  have e₁ : φ = 0 := hw.vanish
  have e₂ : ρ = 0 := hw.rho
  have e₃ : V = 0 := hw.potential
  have e₄ : W = 0 := hw.potential_deriv
  subst φ ρ V W
  simp only [initial,shiftedP,add_sub_cancel]

theorem Slice.metric (hr : Slice c d z w) : metricPart d.1 z = frame d.2.1 := by
  apply Project.free_ext hr.gauge (frame_free _)
  · intro j
    rw [hr.shear,frame_hom]
  intro i
  rw [hr.wave,← field_pair,atom_pack,frame_read]

theorem Slice.configuration (hd : Ball s u.t d) (hr : Slice c d z w) (hw : Vacuum c z w) :
    z = u.z d := by
  have e := congrArg (Real.exp (2*d.1) • ·) (sub_eq_iff_eq_add.mp hr.metric)
  dsimp only at e
  rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul,add_comm,
    ← u.decoded_metric hd] at e
  apply Subtype.ext
  rw [← data_eq,← data_eq,e,hw.field.symm,hw.vanish]
  exact congrArg (fun b => pack (u.q d,b)) (u.phi d).symm

theorem actual_slice (hd : Ball s u.t d) : Slice c d (u.z d) (u.W d) := by
  have e : metricPart d.1 (u.z d) = frame d.2.1 := by
    change Real.exp (-(2*d.1)) • u.q d - delta = _
    rw [u.decoded_metric hd,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul,
      add_sub_cancel_left]
  refine ⟨by rw [e]; exact frame_free _,fun j => by rw [e,frame_hom],fun i => ?_,?_⟩
  · rw [e,← field_pair,atom_pack,frame_read]
  rw [Atlas.W,shifted_initial]
  exact actual_reads hd

#print axioms initial_shifted
#print axioms Slice.configuration
#print axioms actual_slice
end ADM.Quantum.TorusAtlas.Complementary
