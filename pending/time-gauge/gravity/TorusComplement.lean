import TorusComplementSlice
import TorusComplementCurve

/-! # Identification and connected continuation of smooth torus vacuum slices -/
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

def Neutral (d : State) : Prop :=
  seriesCharge (coefficient d.2.1.2) (coefficient d.2.2.2) = 0

/-- An arbitrary vacuum representative satisfying the metric gauge and the TT
measurements is exactly the chart state on the selected small branch. -/
theorem recover (hd : Ball s u.t d) (hr : Slice c d z w) (hw : Vacuum c z w)
    (ha : Small c d (shiftedP c z w)) :
    z = u.z d ∧ w = u.W d ∧ Neutral d := by
  have e := hr.configuration hd hw
  subst z
  have h := (vacuum_iff hd (shifted_sym c _ w) hr.momentum ha).mp
    (by rw [initial_shifted hw]; exact hw)
  refine ⟨rfl,?_,h.2⟩
  exact (initial_shifted hw).symm.trans (by rw [Atlas.W]; congr 1; exact h.1)

/-- The chart provides exactly one smooth representative on the branch if
and only if the three translation charges vanish. -/
theorem unique_iff (hd : Ball s u.t d) :
    (∃! y : Q × ADM.State R, Slice c d y.1 y.2 ∧ Vacuum c y.1 y.2 ∧
      Small c d (shiftedP c y.1 y.2)) ↔ Neutral d := by
  constructor
  · rintro ⟨y,⟨hr,hw,ha⟩,_⟩
    exact (recover hd hr hw ha).2.2
  intro hn
  refine ⟨(u.z d,u.W d),⟨actual_slice hd,(u.vacuum_series hd).mpr hn,?_⟩,?_⟩
  · change Small c d (shiftedP c (u.z d) (u.W d))
    rw [Atlas.W,shifted_initial]
    exact actual_small hd
  rintro y ⟨hr,hw,ha⟩
  exact Prod.ext (recover hd hr hw ha).1 (recover hd hr hw ha).2.1

variable {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y] {v : Y → State}
  {Z : Y → Q} {W : Y → ADM.State R} {y₀ : Y}

/-- If any continuous family of vacuum slices stays in the metric gauge
and has TT coordinates in the chart, a single branch choice determines
the full family. The normalized shifted momentum has no prescribed bound
outside that one parameter value. -/
theorem recover_along (hd : ∀ y, Ball s u.t (v y))
    (hr : ∀ y, Slice c (v y) (Z y) (W y)) (hw : ∀ y, Vacuum c (Z y) (W y))
    (hc : Joint (fun y => shiftedP c (Z y) (W y))) (hv : Continuous (fun y => (v y).1))
    (ha : Small c (v y₀) (shiftedP c (Z y₀) (W y₀))) :
    ∀ y, Z y = u.z (v y) ∧ W y = u.W (v y) ∧ Neutral (v y) := by
  have he : ∀ y, shiftedP c (Z y) (W y) = u.P (v y) := by
    refine along hc hv hd ha fun y hb => ?_
    obtain ⟨eq,ew,_⟩ := recover (hd y) (hr y) (hw y) hb
    rw [eq,ew,Atlas.W,shifted_initial]
  intro y
  exact recover (hd y) (hr y) (hw y) (by rw [he]; exact actual_small (hd y))

#print axioms recover
#print axioms unique_iff
#print axioms recover_along
end ADM.Quantum.TorusAtlas.Complementary
