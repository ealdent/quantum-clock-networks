import TorusCanonicalAutonomousFeed
/-! # One blank launch for the dynamical apparatus -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


private def startup (R : Protocol P L Y) (h : ℝ) (z : System) :
    (n : ℕ) → Bank (Logs R h n)
  | 0 => blankEquiv z
  | _+1 => 0

private def initialCell (R : Protocol P L Y) (h : ℝ) (k : ℕ) (z : System) :
    (i : Step k) → Bank (cells R h k i)
  | .inl (.inl j) => startup R h z j.val
  | .inl (.inr _) => 0
  | .inr _ => 0

/-- At launch just the root is occupied. No information about the
entry phase, the impulses, thresholds or later records occurs here. -/
def blank (R : Protocol P L Y) (h : ℝ) (k : ℕ) (z : System) : Console R h k :=
  WithLp.toLp 2 (fun S => if S = ∅ then initialCell R h k z (layer k S.card) else 0)

variable (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)
variable (base : Reading a) (x : Fock.Space)


def compiled (u : Face (bits k) → ℂ) : Console R h k :=
  spread (stages (tracePath R n q d y h β r t l v k g f base) (layer k) (bits k))
    (R.live h β (g 0) x) u

theorem compiled_norm {u : Face (bits k) → ℂ} {p : ℝ} (hu : Binomial u p) :
    ‖compiled R n q d y h β r t l v k g f base x u‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [compiled,spread_norm,hu.unit,one_mul,R.live_norm]

theorem compiled_blank :
    compiled R n q d y h β r t l v k g f base x (programWave (bits k) 0) =
      blank R h k (R.live h β base x) := by
  refine PiLp.ext fun S => ?_
  rw [compiled,spread_at,wave_blank,blank,PiLp.toLp_apply]
  by_cases hs : S = ∅
  · subst S
    rw [if_pos rfl,if_pos rfl,one_smul]
    change tracePath R n q d y h β r t l v k g f base (layer k (0:Fin (k+1)).val) _ =
      initialCell R h k _ (layer k (0:Fin (k+1)).val)
    rw [first_layer]
    exact trace_enter R n q d y h β r t l v k g f base x
  · rw [if_neg hs,zero_smul,if_neg hs]

theorem compiled_run (τ : ℝ) :
    runbook (raster R n q d y h β r t l v k g f base) τ (blank R h k (R.live h β base x)) =
      compiled R n q d y h β r t l v k g f base x (programWave (bits k) τ) := by
  rw [← compiled_blank R n q d y h β r t l v k g f base x]
  exact cube_evolves ((solved R n q d y h β r t l v k g f).rewire
    (cable R h β k base (g 0))) ((route R n q d y h β r t l v k g f).rewire _) _ _ _

theorem compiled_stationary :
    constraint (raster R n q d y h β r t l v k g f base)
      (compiled R n q d y h β r t l v k g f base x (fun _ => factor (Face (bits k)))) = 0 :=
  (traced R n q d y h β r t l v k g f base).ground (R.live h β (g 0) x)

#print axioms compiled_norm
#print axioms compiled_blank
#print axioms compiled_run
#print axioms compiled_stationary

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
