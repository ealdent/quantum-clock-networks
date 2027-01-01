import TorusCanonicalSuccessiveProcess
/-! # Ideal sequential law, with exact clock tape weights -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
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
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

def updated (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t : Reading a)
    (l v : ℝ) (x : Fock.Space) (i j : Fin 2) : Fock.Space :=
  act q d y s c t v j (act q d y s c r l i x)

def law (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t : Reading a)
    (l v : ℝ) (x : Fock.Space) (i j : Fin 2) : ℝ :=
  ‖updated q d y s c r t l v x i j‖^2

theorem law_total (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t : Reading a)
    (l v : ℝ) (x : Fock.Space) :
    ∑ i, ∑ j, law q d y s c r t l v x i j = ‖x‖^2 := by
  unfold law updated
  simp_rw [(act_complete q d y s c t v).iso]
  exact (act_complete ..).iso _

def ideal (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (x : Fock.Space) (o : Record R h) :=
  (amp R h r o.1.1 * amp R h t o.2.1) • seat R h β t
    (updated q d y s c r t l v x o.1.2 o.2.2)

def target (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (r t : Reading a) (l v : ℝ) (x : Fock.Space) (o : Record R h) :=
  R.law h r o.1.1 * R.law h t o.2.1 * law q d y s c r t l v x o.1.2 o.2.2

theorem ideal_sq (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (x : Fock.Space) (o : Record R h) :
    ‖ideal R q d y h β r t l v x o‖^2 = target R q d y h r t l v x o := by
  rw [ideal,norm_smul,norm_mul,mul_pow,mul_pow,amp_sq,amp_sq,LinearIsometry.norm_map]
  rfl

theorem average (R : Protocol P L Y) (h : ℝ) (r t : Reading a)
    (f : Fin 2 → Fin 2 → ℝ) :
    ∑ o : Record R h, R.law h r o.1.1 * R.law h t o.2.1 * f o.1.2 o.2.2 =
      ∑ i, ∑ j, f i j := by
  simp only [Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum]
  simp only [← Finset.sum_mul,R.law_total,one_mul]

theorem target_total (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (r t : Reading a) (l v : ℝ) (x : Fock.Space) :
    ∑ o, target R q d y h r t l v x o = ‖x‖^2 :=
  (average R h r t _).trans (law_total ..)

#print axioms law_total
#print axioms ideal_sq
#print axioms average
#print axioms target_total

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
