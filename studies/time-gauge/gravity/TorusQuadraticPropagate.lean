import TorusQuadraticUnbounded

/-! # The exact time-dependent oscillator with no number or time cutoff. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

/-- Independent of the clipping chart, shear state, widths and Planck scale. -/
def cutoffLimit (s c : ℝ) (A : Finset Site) (a : ℝ) :
    Limit (TorusUnitary.Core.family (corePath s c A) (fun _ => 1)) atTop a :=
  (TorusUnitary.Core.build (cutoff_agrees s c A a)).some

def propagate (s c : ℝ) (A : Finset Site) (r t : ℝ) : Space ≃ₗᵢ[ℂ] Space :=
  (cutoffLimit s c A (max |r| |t|)).W r t

variable (s c : ℝ) (A : Finset Site) {r t : ℝ}

theorem propagate_eq (hr : |r| ≤ a) (ht : |t| ≤ a) :
    propagate s c A r t = (cutoffLimit s c A a).W r t :=
  Limit.agree _ _ (le_min (le_max_left ..) hr) (le_min (le_max_right ..) ht)

theorem propagate_comp (p r t : ℝ) (x : Space) :
    propagate s c A r t (propagate s c A p r x) = propagate s c A p t x := by
  let b := max |p| (max |r| |t|)
  have hp : |p| ≤ b := le_max_left ..
  have hr : |r| ≤ b := le_trans (le_max_left ..) (le_max_right ..)
  have ht : |t| ≤ b := le_trans (le_max_right ..) (le_max_right ..)
  rw [propagate_eq s c A hr ht,propagate_eq s c A hp hr,propagate_eq s c A hp ht]
  exact (cutoffLimit s c A b).compose p r t x

theorem propagate_self (t : ℝ) (x : Space) : propagate s c A t t x = x :=
  (cutoffLimit s c A _).start _ _

theorem propagate_reverse (r t : ℝ) :
    (propagate s c A r t).symm = propagate s c A t r := by
  rw [propagate,propagate,Limit.reverse,max_comm]

theorem propagate_joint (x : Space) :
    Continuous (fun p : ℝ × ℝ => propagate s c A p.1 p.2 x) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let b := max |p.1| |p.2| + 1
  have h : Continuous (fun q : ℝ × ℝ => max |q.1| |q.2|) :=
    continuous_fst.abs.max continuous_snd.abs
  have hh : ∀ᶠ q : ℝ × ℝ in 𝓝 p, max |q.1| |q.2| < b :=
    h.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  apply ((cutoffLimit s c A b).joint x).continuousAt.congr
  filter_upwards [hh] with q hq
  rw [propagate_eq s c A ((le_max_left ..).trans hq.le) ((le_max_right ..).trans hq.le)]

theorem cutoff_uniform (a : ℝ) (x : Space) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r t, |r| ≤ a → |t| ≤ a →
      ‖(corePath s c A N).evolve 1 r t x - propagate s c A r t x‖ < ε := by
  filter_upwards [(cutoffLimit s c A a).uniform x ε he] with N hN r t hr ht
  rw [propagate_eq s c A hr ht]
  exact hN r t hr ht
#print axioms propagate_eq
#print axioms propagate_comp
#print axioms propagate_self
#print axioms propagate_reverse
#print axioms propagate_joint
#print axioms cutoff_uniform

end ADM.Quantum.Osgood.Quadratic
