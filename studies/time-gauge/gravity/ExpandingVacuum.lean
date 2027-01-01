import ExpandingScalar
import ExpandingRoot
import ExpandingSeries

/-! # Damped branch reduction on arbitrary polynomial input -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def limitNormal (c m : ℝ) (r : R) : Op :=
  kinetic r + drift c r + exponentH c m • scalarDrift r

def dressed (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (r : R) :=
  tilt (exponentH c m) square (phaseNormal t c a u Λ r)

theorem riccati_eq (c κ : ℝ) (z : ℂ) (r : R) :
    tilt z square (carrier κ c r) =
      kinetic r + drift c r + z • scalarDrift r + riccati c κ z • mult (monomial r 2) := by
  have e : br (carrier κ c r) (mult square) =
      scalarDrift r + (Complex.I * (c:ℂ) * (3/4)) • mult (monomial r 2) := by
    rw [carrier,core,drift,mass,left_add,left_add,commute_coeff,add_zero,
      left_smul,trace_quadratic,smul_smul]
    rfl
  rw [tilt,e,left_add,left_smul,br_mult,smul_zero,add_zero,scalar_quadratic,
    carrier,core,mass,coeffOp,riccati]
  module

theorem vacuum_eq {c κ m : ℝ} (hm : κ = m^2 + rateH c^2) (r : R) :
    tilt (exponentH c m) square (carrier κ c r) = limitNormal c m r := by
  rw [riccati_eq,root_eval,hm,add_sub_cancel_right,sub_self,zero_div,
    Complex.ofReal_zero,zero_smul,add_zero]
  rfl

theorem kinetic_seed (r : R) : kinetic r seed = 0 := by
  apply Subtype.ext
  funext q
  rw [kinetic,seed,Positivity.unit,Calculus.H_wave]
  change Domain.amp _ _ _ q = 0
  simp [Domain.amp,scalarNormal,Region.normal,value_zero]

theorem kinetic_atom (r : R) (a : L) : kinetic r (atom a) = 0 := by
  apply Subtype.ext
  funext q
  rw [kinetic,atom,Positivity.atom,Calculus.H_wave]
  change Domain.amp _ _ _ q = 0
  simp [Domain.amp,scalarNormal,Region.normal,value_zero]

theorem vacuum (c m : ℝ) (r : R) : limitNormal c m r seed = 0 := by
  simp only [limitNormal,drift,scalarDrift,LinearMap.add_apply,LinearMap.smul_apply,br_apply,
    mult_seed,kinetic_seed,kinetic_atom,trace_seed,map_zero,sub_zero,smul_zero,add_zero]

theorem Series.tilted {δ : ℝ} {f : ℝ → Op} (h : Series δ f) (z : ℂ) (a : L) :
    Series δ (fun t => tilt z a (f t)) := by
  induction h with
  | term A d hd =>
    simp only [tilt_smul]
    exact term _ _ hd
  | zero =>
    simp only [tilt,left_zero,smul_zero,add_zero]
    exact zero
  | add _ _ h k =>
    simp only [tilt_add]
    exact h.add k

theorem Tracks.tilted {δ : ℝ} {f : ℝ → Op} {A : Op} (h : Tracks δ f A) (z : ℂ) (a : L) :
    Tracks δ (fun t => tilt z a (f t)) (tilt z a A) := by
  have e (B : Op) : tilt z a (B-A) = tilt z a B - tilt z a A := by
    simp only [tilt,left_sub]
    module
  unfold Tracks at *
  simpa only [e] using h.tilted z a

theorem dressed_limit {u : Interaction} {c a m Λ κ b d : ℝ} (h : Model u κ b d)
    (hc : Branch Λ c) (ha : a*c = -4) (hm : κ = m^2 + rateH c^2) (r : R) :
    Tracks (2/3) (fun t => dressed t c a m u Λ r) (limitNormal c m r) := by
  rw [← vacuum_eq hm]
  exact Tracks.tilted (two_thirds h hc ha r) _ _

#print axioms riccati_eq
#print axioms vacuum_eq
#print axioms kinetic_seed
#print axioms kinetic_atom
#print axioms vacuum
#print axioms Tracks.tilted
#print axioms dressed_limit

end ADM.Quantum.Response
