import SliceWeylProjectorRotation

/-! # Single- and double-curl polarization sums -/
noncomputable section
namespace ADM.Slice.Tidal.Projector
open Quantum
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {k : Vec ℝ} {A B : Tensor ℝ}


def curlPi (k : Vec ℝ) (i j : I) : Tensor ℝ :=
  fun m n => ∑ a, J k i a * piTT k a j m n

theorem piTT_sym (k : Vec ℝ) (i j m n : I) :
    piTT k i j m n = piTT k m n i j := by
  rw [piTT,piTT,P_sym k m i,P_sym k n j,P_sym k m j,P_sym k n i]
  ring

theorem curlPi_row (k : Vec ℝ) (i j m n : I) :
    curlPi k i j m n = curl k (piTT k m n) i j := by
  simp only [curlPi,curl,piTT_sym k _ j m n]

theorem curlPi_skew (k : Vec ℝ) (i j m n : I) :
    curlPi k i j m n = -curlPi k m n i j := by
  by_cases hk : k = 0
  · simp [hk,curlPi,J_zero]
  have e := curl_skew k (piTT k m n) (piTT k i j)
  rw [pair_comm,reproduce (piTT_tt hk m n).curl,reproduce (piTT_tt hk i j).curl] at e
  rw [curlPi_row,curlPi_row]
  exact e

/-- The second curl acts on the *other* tensor slot. Its sign is positive. -/
theorem double_curl (k : Vec ℝ) (i j m n : I) :
    (∑ b, J k m b * curlPi k i j b n) = sq k * piTT k i j m n := by
  by_cases hk : k = 0
  · simp [hk,J_zero,sq]
  calc
    _ = -curl k (curl k (piTT k i j)) m n := by
      simp only [curlPi_skew k i j _ n,curlPi_row k _ n i j,curl,mul_neg,Finset.sum_neg_distrib]
    _ = _ := by
      rw [curl_twice (piTT_tt hk i j),Pi.smul_apply,Pi.smul_apply,smul_eq_mul,neg_mul,neg_neg]

/-- One curl on a sum of paired polarization tensors. -/
private theorem sum_curl (k : Vec ℝ) (U : Fin 2 → Tensor ℝ) (i j : I)
    (V : Fin 2 → ℝ) :
    (∑ d, curl k (U d) i j * V d)/2 =
      ∑ a, J k i a * ((∑ d, U d a j * V d)/2) := by
  simp only [curl,Finset.sum_mul,mul_div_assoc',Finset.mul_sum,← Finset.sum_div,mul_assoc]
  rw [Finset.sum_comm]

theorem lattice_curl_sum {p : LatticeTT.Lattice} (hp : p ≠ 0) (i j m n : I) :
    (∑ d, LatticeTT.turn p (LatticeTT.pol p d) i j * LatticeTT.pol p d m n)/2 =
      curlPi (fun a => (p a : ℝ)) i j m n := by
  simp only [← curl_lattice]
  rw [sum_curl]
  simp only [lattice_sum hp,curlPi]

theorem lattice_double_sum {p : LatticeTT.Lattice} (hp : p ≠ 0) (i j m n : I) :
    (∑ d, LatticeTT.turn p (LatticeTT.pol p d) i j *
      LatticeTT.turn p (LatticeTT.pol p d) m n)/2 =
      sq (fun a => (p a : ℝ)) * piTT (fun a => (p a : ℝ)) i j m n := by
  rw [← double_curl]
  have e := sum_curl (fun a => (p a : ℝ)) (LatticeTT.pol p) m n
    (fun d => LatticeTT.turn p (LatticeTT.pol p d) i j)
  simp only [curl_lattice,mul_comm _ (LatticeTT.turn p _ i j),lattice_curl_sum hp] at e
  exact e

#print axioms curlPi_skew
#print axioms double_curl
#print axioms lattice_curl_sum
#print axioms lattice_double_sum
end ADM.Slice.Tidal.Projector
