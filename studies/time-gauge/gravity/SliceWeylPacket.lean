import SliceWeylPair

/-! # Spatial probes for the two types of tidal field. -/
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

theorem pair_nonneg (p : Profile δ) (u : Slot) (k : Momentum) : 0 ≤ pair p u u k :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem pair_le (p : Profile δ) (u : Slot) (k : Momentum) :
    pair p u u k ≤ 2 * weight p k := by
  suffices h : ∀ i j, pair p (E i j) (E i j) k ≤ 2 * weight p k by
    cases u with
    | E i j => exact h i j
    | B i j => rw [pair_BB]; exact h i j
  intro i j
  by_cases hk : k = 0
  · subst k; rw [pair_zero]; exact mul_nonneg zero_le_two (weight_nonneg _ _)
  have r : (∑ a, ∑ b, pair p (E a b) (E a b) k) = 2 * weight p k := by
    simp only [pair_EE,← Finset.mul_sum,piTT_trace (wave_ne hk),mul_comm]
  rw [← r]
  have h (a b : I) : 0 ≤ pair p (E a b) (E a b) k := pair_nonneg _ _ _
  exact (Finset.single_le_sum (fun b _ => h i b) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => h a b)) (Finset.mem_univ i))

theorem pair_sum (p : Profile δ) (u : Slot) : Summable (pair p u u) :=
  Summable.of_nonneg_of_le (pair_nonneg p u) (pair_le p u) ((weight_sum p).mul_left 2)

/-- Positive-frequency creation coefficients. Each **individual** spatial
probe uses the Fourier amplitude area p k, not its square root. -/
def signal (p : Profile δ) (k : Momentum) (d : Fin 2) (u : Slot) : ℝ :=
  Real.sqrt (area p k) * amplitude p k d u

def packet (p : Profile δ) (u : Slot) (t : ℝ) (x : X) (m : Fock.Mode) : ℂ :=
  phase (omega m.1*t - angle m.1 x) * (signal p m.1 m.2 u : ℂ)

theorem packet_zero (p : Profile δ) (u : Slot) (t : ℝ) (x : X) (d : Fin 2) :
    packet p u t x (0,d) = 0 := by
  cases u <;> simp [packet,signal,amplitude,strength,weight]

theorem strength_signal (p : Profile δ) (k : Momentum) :
    Real.sqrt (area p k) * strength p k = area p k * Real.sqrt (omega k ^ 3 / 2) := by
  rw [strength,weight,mul_div_right_comm,Real.sqrt_mul (by
    exact div_nonneg (pow_nonneg (energy_nonneg _) _) zero_le_two),mul_left_comm,
    Real.mul_self_sqrt (area_nonneg p k),mul_comm]

theorem norm_packet (p : Profile δ) (u : Slot) (t : ℝ) (x : X) (m : Fock.Mode) :
    ‖packet p u t x m‖ ^ 2 = area p m.1 * (amplitude p m.1 m.2 u * amplitude p m.1 m.2 u) := by
  rw [packet,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    signal,mul_pow,Real.sq_sqrt (area_nonneg p m.1),pow_two]
theorem packet_sum (p : Profile δ) (u : Slot) (t : ℝ) (x : X) :
    Summable (fun m => ‖packet p u t x m‖^2) := by
  refine (summable_prod_of_nonneg (fun m => sq_nonneg _)).mpr ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  simp only [tsum_fintype,norm_packet,← Finset.mul_sum]
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (area_nonneg p k) (pair_nonneg p u k)) (fun k => ?_)
    ((pair_sum p u).mul_left (∑' j, area p j))
  exact mul_le_mul_of_nonneg_right
    ((area_sum p).le_tsum k (fun j _ => area_nonneg p j)) (pair_nonneg p u k)

theorem signal_mul {η : ℝ} (w : Profile η) (hw : ∀ k, area w k = area p k * area q k)
    (u v : Slot) (k : Momentum) (d : Fin 2) :
    signal p k d u * signal q k d v = amplitude w k d u * amplitude w k d v := by
  have h : Real.sqrt (area p k) * strength p k * (Real.sqrt (area q k) * strength q k) =
      strength w k * strength w k := by
    rw [strength_signal,strength_signal,mul_mul_mul_comm,Real.mul_self_sqrt
      (div_nonneg (pow_nonneg (energy_nonneg k) _) zero_le_two),← pow_two,strength_sq,weight,hw]
    ring
  have prod (a b : ℝ) : Real.sqrt (area p k) * (strength p k * a) *
      (Real.sqrt (area q k) * (strength q k * b)) = strength w k * a * (strength w k * b) := by
    linear_combination a * b * h
  cases u <;> cases v <;> exact prod _ _

#print axioms pair_nonneg
#print axioms pair_le
#print axioms pair_sum
#print axioms packet_zero
#print axioms strength_signal
#print axioms norm_packet
#print axioms packet_sum
#print axioms signal_mul

end Tidal

end ADM.Slice
