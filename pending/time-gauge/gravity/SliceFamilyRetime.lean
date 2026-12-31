import SliceFamilyBase

/-! # Sampling the coefficients at a smooth translated time, with fixed tangent variables -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000

def atEvent (φ : ℝ → ℝ) (a : ℝ) (p : V) : V := (φ (p.1+a),p.2)

def atJet (φ : ℝ → ℝ) (a : ℝ) (z : Jet) : Jet := (atEvent φ a z.1,z.2)

variable {φ : ℝ → ℝ}

theorem event_smooth (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : ℝ × V => atEvent φ p.1 p.2) :=
  (hφ.comp (contDiff_snd.fst.add contDiff_fst)).prodMk contDiff_snd.snd

theorem jet_smooth (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : ℝ × Jet => atJet φ p.1 p.2) :=
  ((event_smooth hφ).comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd

theorem jet_fixed (hφ : ContDiff ℝ ∞ φ) (a : ℝ) :
    ContDiff ℝ ∞ (atJet φ a) :=
  (jet_smooth hφ).comp (contDiff_const.prodMk contDiff_id)

/-- A new family of metrics. The immersion differential is held fixed
when moving the base event. There is no tangent map of φ here. -/
def retime (f : Frame) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : ℝ) : Frame where
  dom := atJet φ a ⁻¹' f.dom
  isOpen := f.isOpen.preimage (jet_fixed hφ a).continuous
  g := f.g ∘ atEvent φ a
  n := f.n ∘ atJet φ a
  up := f.up ∘ atJet φ a
  smooth := f.smooth.comp (jet_fixed hφ a).contDiffOn (mapsTo_preimage _ _)
  smoothUp := f.smoothUp.comp (jet_fixed hφ a).contDiffOn (mapsTo_preimage _ _)
  sym z hz := f.sym (atJet φ a z) hz
  unit z hz := f.unit (atJet φ a z) hz
  orth z hz := f.orth (atJet φ a z) hz
  pos z hz := f.pos (atJet φ a z) hz
  raise z hz := f.raise (atJet φ a z) hz

variable (f : Frame) (hφ : ContDiff ℝ ∞ φ)

theorem joint_open : IsOpen (joint (retime f hφ)) :=
  f.isOpen.preimage (jet_smooth hφ).continuous

theorem joint_n :
    ContDiffOn ℝ ∞ (fun p : ℝ × Jet => (retime f hφ p.1).n p.2) (joint (retime f hφ)) :=
  f.smooth.comp (jet_smooth hφ).contDiffOn (fun _ h => h)

theorem joint_up :
    ContDiffOn ℝ ∞ (fun p : ℝ × Jet => (retime f hφ p.1).up p.2) (joint (retime f hφ)) :=
  f.smoothUp.comp (jet_smooth hφ).contDiffOn (fun _ h => h)

theorem covered_iff (a : ℝ) (v : V) :
    Dual.Covered (retime f hφ a) v ↔ Dual.Covered f (atEvent φ a v) := Iff.rfl

theorem retime_g (a : ℝ) (v : V) :
    (retime f hφ a).g v = f.g (atEvent φ a v) := rfl

theorem retime_scalar (a : ℝ) (v : V) :
    Dual.scalar (retime f hφ a) v = Dual.scalar f (atEvent φ a v) := by
  by_cases h : Dual.Covered (retime f hφ a) v
  · simp only [Dual.scalar, if_pos h, if_pos ((covered_iff f hφ a v).mp h), retime_g]
  · simp only [Dual.scalar, if_neg h, if_neg (mt (covered_iff f hφ a v).mpr h)]

theorem retime_normal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℝ} {S : Finset X} {Y : Surface}
    (hg : Good (retime f hφ a) S Y) (x : X) (i : TiltIndex) :
    Dual.normal (retime f hφ a) E S Y x i =
      Pair.component i (f.n (atJet φ a (jet Y x))) • (1 : Pair.Op E) :=
  Dual.normal_eq _ hg x i

def events (F : ℝ → Frame) : Set (ℝ × V) := {p | Dual.Covered (F p.1) p.2}

theorem events_open : IsOpen (events (retime f hφ)) :=
  (Dual.covered_open f).preimage (event_smooth hφ).continuous

theorem joint_g :
    ContDiffOn ℝ ∞ (fun p : ℝ × V => (retime f hφ p.1).g p.2) (events (retime f hφ)) := by
  intro p hp
  exact ((Dual.ambient_smooth ((covered_iff f hφ _ _).mp hp)).comp p
    (event_smooth hφ).contDiffAt).contDiffWithinAt

theorem joint_scalar :
    ContDiffOn ℝ ∞ (fun p : ℝ × V => Dual.scalar (retime f hφ p.1) p.2)
      (events (retime f hφ)) := by
  simp only [retime_scalar]
  intro p hp
  have hc := (covered_iff f hφ p.1 p.2).mp hp
  exact ((Dual.scalar_smooth hc (Dual.ambient_smooth hc)).comp p
    (event_smooth hφ).contDiffAt).contDiffWithinAt

#print axioms retime
#print axioms joint_open
#print axioms joint_n
#print axioms joint_up
#print axioms retime_scalar
#print axioms retime_normal
#print axioms joint_g
#print axioms joint_scalar

end ADM.Slice.Family
