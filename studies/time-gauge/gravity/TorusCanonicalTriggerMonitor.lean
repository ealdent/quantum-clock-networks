import TorusCanonicalTriggerBase
/-! # Exact normalization and decision rule for every physical sampling tree -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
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
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g f : ℕ → Reading a}

theorem transport (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) (β : ScaleTT.Frame)
    (r t : Reading a) :
    star (Successive.move ρ w h β r t) * Successive.move ρ w h β r t = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact (Successive.move ρ w h β r t).norm_map_iff_adjoint_comp_self.mp (move_norm ρ w h β r t)

private theorem star_end (A B : End) : star (A * B) = star B * star A := star_mul A B

private theorem subroutine {ι : Type} [Fintype ι] {A : ι → End}
    (ha : Complete A) (Z : End) :
    ∑ z, star (A z * Z) * (A z * Z) = star Z * Z := by
  unfold Complete at ha
  simp only [star_end,mul_assoc]
  simp_rw [← mul_assoc (star (A _)) (A _) Z,← Finset.mul_sum,← Finset.sum_mul,ha,one_mul]

theorem monitor_complete (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame)
    (r : Reading a) (n : ℕ) (g : ℕ → Reading a) :
    Complete (monitor R h β r n g) := by
  induction n generalizing g with
  | zero =>
    unfold Complete
    rw [sum_initial]
    simp [monitor]
  | succ n ih =>
    unfold Complete
    rw [sum_step]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (tape_complete R h)
    by_cases hi : r.val ≤ L.display i
    · simp [monitor,hi]
    · simp only [monitor,if_neg hi,star_zero,zero_mul,zero_add]
      rw [subroutine (ih (tail g)),star_end,mul_assoc,
        ← mul_assoc (star (Successive.move ..)) (Successive.move ..),transport,one_mul]

theorem mass_one (R : Protocol P L Y) (h : ℝ) (r : Reading a) (n : ℕ)
    (g : ℕ → Reading a) : ∑ z, mass R h r n g z = 1 := by
  induction n generalizing g with
  | zero => rw [sum_initial]; simp [mass,amplitude]
  | succ n ih =>
    rw [sum_step]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (R.law_total h (g 0))
    by_cases hi : r.val ≤ L.display i
    · simp [mass,amplitude,hi,amp_sq]
    · have he := ih (tail g)
      unfold mass at he
      simp only [mass,amplitude,if_neg hi,norm_zero,zero_pow (by decide : 2 ≠ 0),
        zero_add,norm_mul,mul_pow,amp_sq,← Finset.mul_sum,he,mul_one]

def obeys (R : Protocol P L Y) (h : ℝ) (r : Reading a) :
    {n : ℕ} → Logs R h n → Prop
  | 0,_ => True
  | _+1,(i,none) => r.val ≤ L.display i
  | _+1,(i,some z) => L.display i < r.val ∧ obeys R h r z

/-- Positive probability requires a crossing at the first accepted record
or exhaustion of all n samples with every display below threshold. -/
theorem monitor_obeys (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame)
    (r : Reading a) (n : ℕ) (g : ℕ → Reading a) (z : Logs R h n)
    (hz : monitor R h β r n g z ≠ 0) : obeys R h r z := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    obtain ⟨i,_|z⟩ := z
    · by_contra hh
      exact hz (if_neg hh)
    · have hi : ¬r.val ≤ L.display i := fun hv => hz (if_pos hv)
      exact ⟨lt_of_not_ge hi,ih (tail g) z (fun he => hz (by simp [monitor,hi,he]))⟩

#print axioms transport
#print axioms monitor_complete
#print axioms mass_one
#print axioms monitor_obeys

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
