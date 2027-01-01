import TorusCanonicalInstall
import TorusQuadraticControl

/-! # Stationary instruments calibrated to the conformal wave clock -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral)
open Pair.Sample (signal)
open Sequence (origin)

set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n m : ℕ} {P Q : instruments}

variable (ρ : TorusQuantum.Width) (w : Window u a)

/-- The path used for preparation of the detector, before the time is unknown. -/
def installed (s c : ℝ) (P : instruments) (t : Reading a) : instruments :=
  install s c t.val P

/-- The manufactured instrument, independent of time, of the matched frame
and of the Planck parameter. -/
def detector (w : Window u a) (P : instruments) (n m : ℕ) : instruments :=
  Control.detector w (installed s c P) n m

/-- The nonlinear Heisenberg observable of the fixed detector. -/
def actual (ρ : TorusQuantum.Width) (w : Window u a) (β : ScaleTT.Frame) (h : ℝ)
    (n m : ℕ) (P : instruments) (t : Reading a) : End :=
  observe (clockU (atPlanck β h) ρ w t.val) (detector w P n m).val

/-- The target Heisenberg observable on the freely rotating wave coordinates. -/
def free (s c : ℝ) (P : instruments) (t : Reading a) : End :=
  observe (light s c t.val) P.val

theorem light_zero (s c : ℝ) (x : ↥neutral) : light s c 0 x = x := by
  apply Subtype.ext
  change rotate (wave s c 0) x.val = x.val
  refine lp.ext (funext fun μ => ?_)
  have hz : energy (wave s c 0) μ = 0 := by
    induction μ using Multiset.induction_on with
    | empty => simp [energy]
    | cons j μ ih =>
      rw [energy_cons,ih,add_zero]
      rcases j with k | ⟨i,d⟩ <;> simp [slotAngle,wave,Pair.waveAngle]
  rw [rotate_apply,hz,rotor_zero,one_mul]

theorem beam_zero (s c t : ℝ) : beam s c 0 t = light s c t := by
  apply LinearIsometryEquiv.ext
  intro x
  have hz : (light s c 0).symm x = x := (light s c 0).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply,light_zero])
  rw [beam,LinearIsometryEquiv.trans_apply,hz]

theorem exact_step (hp : Supported A P.val) (t : Reading a) (x : ↥neutral) :
    (dynamics w (origin w) t (installed s c P t)).val (dial s c A 0 x) =
      dial s c A 0 (free s c P t x) := by
  have e := install_exact w (origin w) t hp
  change observe (dial s c A 0) (dynamics w (origin w) t (installed s c P t)).val =
    observe (beam s c 0 t.val) P.val at e
  rw [beam_zero] at e
  have eq := DFunLike.congr_fun e x
  rw [observe_apply] at eq
  rw [free,← eq,LinearIsometryEquiv.apply_symm_apply]

theorem detector_support (hp : Supported A P.val) (n m : ℕ) :
    Supported (A ∪ Pair.band m) (detector w P n m).val :=
  Control.detector_support w (F:=installed s c P) (fun t => install_support s c t hp) n m

theorem detector_norm (hp : Supported A P.val) (hb : ‖P.val‖ ≤ 1)
    (hm : Disjoint A (Pair.band m)) (n : ℕ) : ‖(detector w P n m).val‖ ≤ 1 :=
  Control.detector_norm w (F:=installed s c P) (fun t => install_support s c t hp)
    (fun t => (install_norm s c t P).trans_le hb) hm n

theorem actual_norm (hp : Supported A P.val) (hb : ‖P.val‖ ≤ 1)
    (hm : Disjoint A (Pair.band m)) (n : ℕ) (β : ScaleTT.Frame) (h : ℝ) (t : Reading a) :
    ‖actual ρ w β h n m P t‖ ≤ 1 := by
  rw [actual,observe_norm]
  exact detector_norm w hp hb hm n

theorem free_joint (s c : ℝ) (P : instruments) :
    Continuous (fun z : Reading a × ↥neutral => free s c P z.1 z.2) := by
  let U : Reading a × ↥neutral → Physical := fun z => light s c z.1.val
  have hu : ∀ x, Continuous fun z => U z x := fun x =>
    (light_continuous s c x).comp (continuous_subtype_val.comp continuous_fst)
  exact move (U:=fun z => (U z).symm) (reverse hu)
    (P.val.continuous.comp (move hu continuous_snd))

#print axioms exact_step
#print axioms detector_norm
#print axioms free_joint
end ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
