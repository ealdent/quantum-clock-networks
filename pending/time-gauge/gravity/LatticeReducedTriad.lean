import LatticeReducedProbe
import TensorCubicVertex

/-! # A finite, on-constraint test of the signed Einstein triad -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)
open HJ.Flow.DeSitter.Torus (Triad)
open HJ.TensorCubic (planeMode V)
open LatticeCharge (idx index_eq)
open TensorForm (vector)

def setting (i : Site) (a : ℝ) : Data := fun j =>
  if j = idx i 0 then Real.cos a else if j = idx i 1 then Real.sin a else 0

theorem setting_eq (S : Finset Site) {i : Site} (hi : i ∈ S) (a : ℝ) :
    metricField S (setting i a) = planeMode i a := by
  have e : synth S (setting i a) =
      Real.cos a • vector (idx i 0) + Real.sin a • vector (idx i 1) := by
    rw [synth,Finset.sum_eq_single_of_mem i hi]
    · simp [LatticeCharge.sectionField,setting,index_eq]
    · intro k _ ne
      simp [LatticeCharge.sectionField,setting,index_eq,ne]
  rw [metricField,e]
  funext m n
  change Real.cos a • tensor i.1.val (LatticeTT.pol i.1.val i.2) (TensorForm.shift 0) m n +
    Real.sin a • tensor i.1.val (LatticeTT.pol i.1.val i.2) (TensorForm.shift 1) m n = _
  apply eval_ext
  intro y
  simp [TensorForm.shift,planeMode,tensor,sine_eval,Real.sin_add]
  ring

/-- The seven polarization inputs, each accompanied by its two quadratic
coordinate calibration inputs. Duplicates need only be tested once. -/
def settings (S : Finset Site) (x y z : Data) : List Data :=
  [x+y+z,x+y,x+z,y+z,x,y,z].flatMap fun w => [w,w+bend S w,bend S w]

theorem settings_length (S : Finset Site) (x y z : Data) :
    (settings S x y z).length = 21 := rfl

variable {s c : ℝ}

theorem list_vacuum {S : Finset Site} (u : Probes s c S) (l : List Data) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ w ∈ l, Vacuum c (pencil s (metricField S w) t) ((u w).W t) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    filter_upwards [(u a).vacuum,ih] with t h h'
    exact List.forall_mem_cons.mpr ⟨h,h'⟩

def scan (g : Triad) (u : Probes s c g.support) (a b d t : ℝ) :=
  seven (fun w => measured u w t) (setting g.a a) (setting g.b b) (setting g.d d) / t^3

theorem scan_limit (g : Triad) (u : Probes s c g.support) (a b d : ℝ) :
    Tendsto (scan g u a b d) (𝓝[≠] 0) (𝓝 (-(Real.exp s * (V g * Real.sin (a+b-d))))) := by
  have e := seven_limit u (setting g.a a) (setting g.b b) (setting g.d d)
  rw [setting_eq g.support (show g.a ∈ g.support by simp [Triad.support]),
    setting_eq g.support (show g.b ∈ g.support by simp [Triad.support]),
    setting_eq g.support (show g.d ∈ g.support by simp [Triad.support]),
    HJ.TensorCubic.V_phase] at e
  exact e

theorem cosine_limit (g : Triad) (u : Probes s c g.support) :
    Tendsto (scan g u (Real.pi/2) (Real.pi/2) (Real.pi/2)) (𝓝[≠] 0) (𝓝 (-(Real.exp s * V g))) := by
  simpa only [add_sub_cancel_right,Real.sin_pi_div_two,mul_one] using
    scan_limit g u (Real.pi/2) (Real.pi/2) (Real.pi/2)

theorem cosine_detects (g : Triad) (hv : V g ≠ 0) (u : Probes s c g.support) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), scan g u (Real.pi/2) (Real.pi/2) (Real.pi/2) t ≠ 0 ∧
      ∀ w ∈ settings g.support (setting g.a (Real.pi/2)) (setting g.b (Real.pi/2))
        (setting g.d (Real.pi/2)),
        Vacuum c (pencil s (metricField g.support w) t) ((u w).W t) := by
  have h := (cosine_limit g u).eventually (eventually_ne_nhds
    (neg_ne_zero.mpr (mul_ne_zero (Real.exp_pos s).ne' hv)))
  exact h.and ((list_vacuum u _).filter_mono nhdsWithin_le_nhds)

#print axioms scan_limit
#print axioms cosine_detects
end ADM.Quantum.LatticeReduced
