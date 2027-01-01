import SliceWeylRead

/-! # Every component of both tidal tensors has a unit-frequency response. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000
open Quantum.LatticeTT (turn pol)
open scoped ComplexConjugate
set_option maxRecDepth 3000
open Slot
open WaveSharp (angle_sub angle_neg angle_add)
variable {ε r : ℝ} {q : Profile ε} {u v : Slot}

def unitWave (m : I) : Momentum := fun i => if i = m then 1 else 0

theorem unitWave_ne (m : I) : unitWave m ≠ 0 := by
  intro h
  simpa [unitWave] using congrFun h m

theorem unitWave_freq (m : I) : omega (unitWave m) = 1 := by
  simp [omega,unitWave,ite_pow]

theorem unitWave_area (p : Profile δ) (m : I) : area p (unitWave m) = p.a 1 := by
  simp [area,unitWave,apply_ite p.a,p.zero]

theorem diagonal (k : Vec ℝ) (i j : I) :
    piTT k i j i j = P k i i * P k j j / 2 := by
  rw [piTT,P_sym k j i]
  ring

theorem unitWave_pair (p : Profile δ) {m i j : I} (hi : i ≠ m) (hj : j ≠ m) :
    pair p (E i j) (E i j) (unitWave m) = p.a 1 / 2 := by
  rw [pair_EE,diagonal,weight,unitWave_freq,unitWave_area]
  simp [P,wave,unitWave,hi,hj,ADM.delta]
  ring

theorem witness (p : Profile δ) (u : Slot) :
    ∃ k : Momentum, omega k = 1 ∧ pair p u u k = p.a 1 / 2 := by
  have h : ∀ i j : I, ∃ m : I, i ≠ m ∧ j ≠ m := by decide
  cases u with
  | E i j =>
    obtain ⟨m,hi,hj⟩ := h i j
    exact ⟨_,unitWave_freq m,unitWave_pair p hi hj⟩
  | B i j =>
    obtain ⟨m,hi,hj⟩ := h i j
    exact ⟨_,unitWave_freq m,by rw [pair_BB,unitWave_pair p hi hj]⟩
theorem packet_ne (p : Profile δ) (u : Slot) (t : ℝ) (x : X) : packet p u t x ≠ 0 := by
  intro hn
  obtain ⟨k,-,he⟩ := witness (p.combine p) u
  have h (d : Fin 2) : signal p k d u = 0 := by
    by_contra h
    have hp : phase (omega k * t - angle k x) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
    exact mul_ne_zero hp (Complex.ofReal_ne_zero.mpr h) (congrFun hn (k,d))
  have ha := (p.combine p).one
  rw [pair] at he
  simp only [← signal_mul _ (combine_area p p),h,zero_mul,Finset.sum_const_zero] at he
  linarith

theorem vacuum_leaves (p : Profile δ) (u : Slot) (t : ℝ) (x : X) :
    Fock.toAmbient (Fock.embed (read p u t x Fock.ground)) ∉
      Quantum.AntiWick.Infinite.neutral :=
  Fock.leaves_neutral (packet_sum p u t x) (packet_zero p u t x) (packet_ne p u t x)

#print axioms unitWave_ne
#print axioms unitWave_freq
#print axioms unitWave_area
#print axioms diagonal
#print axioms unitWave_pair
#print axioms witness
#print axioms packet_ne
#print axioms vacuum_leaves

end Tidal

end ADM.Slice
