import SliceWeylOverlap
import SliceWeylFock
import SliceWeylProbeCombine

/-! # Exact locality of sharp radiative tidal operators with independent spatial probes. -/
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

open Fock (Core radiation embed)

theorem combine_area (p : Profile δ) (q : Profile ε) (k : Momentum) :
    area (p.combine q) k = area p k * area q k := by
  simp only [area,Smear.Profile.combine_a,Finset.prod_mul_distrib]

/-- Both helicities on the common finite-particle domain, with both
zero-momentum slots absent. Time is conformal and the factor √ℏ/(2a)
is kept outside this rescaled observable. -/
def read (p : Profile δ) (u : Slot) (t : ℝ) (x : X) : Module.End ℂ Core :=
  radiation (packet p u t x) (packet_sum p u t x) (packet_zero p u t x)

theorem read_sym (p : Profile δ) (u : Slot) (t : ℝ) (x : X) (a b : Core) :
    ⟪embed (read p u t x a),embed b⟫_ℂ = ⟪embed a,embed (read p u t x b)⟫_ℂ :=
  Fock.radiation_sym (packet_sum p u t x) (packet_zero p u t x) a b

theorem read_ccr (p : Profile δ) (q : Profile ε) (u v : Slot) (r t : ℝ) (x y : X) :
    read p u r x * read q v t y - read q v t y * read p u r x =
      (∑' k, kernel (p.combine q) u v (t-r) (x-y) k) • (1 : Module.End ℂ Core) :=
  Fock.radiation_comm _ _ _ _ (ccr_sum (combine_area p q) u v r t x y)

theorem read_commute (p : Profile δ) (q : Profile ε) (u v : Slot)
    (h : δ + ε + |t-r|/2 < chord x y) :
    Commute (read p u r x) (read q v t y) := by
  apply sub_eq_zero.mp
  rw [read_ccr,(kernel_zero (p.combine q) u v h).tsum_eq,zero_smul]

theorem packet_shift (p : Profile δ) (u : Slot) (r t : ℝ) (x y : X) :
    Fock.shift t (-y) (packet p u r x) = packet p u (r+t) (x+y) := by
  funext m
  have ha : angle m.1 (-y) = -angle m.1 y := by simp [angle,Finset.sum_neg_distrib]
  simp only [Fock.shift,packet,ha,angle_add,← mul_assoc,← phase_add]
  congr 2
  ring

theorem read_shift (p : Profile δ) (u : Slot) (r t : ℝ) (x y : X) (a : Core) :
    Fock.flow (-t) (Fock.spatial (-y) (embed (read p u r x a))) =
      embed (read p u (r+t) (x+y) (Fock.translate t (-y) a)) := by
  have h := Fock.radiation_shift t (-y) (packet_sum p u r x) (packet_zero p u r x) a
  simp only [packet_shift] at h
  exact h
#print axioms combine_area
#print axioms read_sym
#print axioms read_ccr
#print axioms read_commute
#print axioms packet_shift
#print axioms read_shift

end Tidal

end ADM.Slice
