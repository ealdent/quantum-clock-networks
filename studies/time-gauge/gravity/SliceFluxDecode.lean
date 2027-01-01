import SliceFluxAllowed

/-! # One finite pulse strength is enough in a neighborhood of each starting graph -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal.Fock (Space ground)
variable {V U : R} {x y : Space} {c d : ℝ}

theorem base_small (h : Spacelike T) (k : Spacelike V) (hx : ‖x‖=1)
    (i : Index) (q : Center) (n : ℕ) :
    |reading k x i T (carrier i.1 (mask q n))| < 8 := by
  obtain ⟨m,u⟩ := i
  rw [carrier_read h k hx,abs_mul]
  have he : |avg (C T (freq m.val.1) m.val.1 (offset u) * mask q n)| < 2 := by
    apply boundAvg
    intro z
    rw [map_mul,C_eval,abs_mul,abs_of_nonneg (mask_mem q n z).1]
    exact (mul_le_one₀ (Real.abs_cos_le_one _) (mask_mem q n z).1
      (mask_mem q n z).2).trans_lt (by norm_num)
  norm_num
  linarith

theorem decode_probability (h : Spacelike T) (g : Spacelike U) (k : Spacelike V)
    (hx : ‖x‖=1) (hy : ‖y‖=1) {i : Index} {F G : Data}
    (hf : |reading k x i T F| < 8) (hg : |reading k y i U G| < 8)
    (he : chance k x i T F (1/16) = chance k y i U G (1/16)) :
    reading k x i T F = reading k y i U G := by
  rw [chance_eq h k hx,chance_eq g k hy] at he
  rw [reading_eq h k hx] at hf ⊢
  rw [reading_eq g k hy] at hg ⊢
  have ht {a : ℝ} (ha : |a| < 8) : |2*(1/16)*a| ≤ π/2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2*(1/16))]
    linarith [Real.two_le_pi]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ)*(1/16) ≠ 0)
  apply Real.injOn_sin (abs_le.mp (ht hf)) (abs_le.mp (ht hg))
  linarith only [he]
#print axioms base_small
#print axioms decode_probability

end ADM.Slice.GraphFlux.ProperNormal
