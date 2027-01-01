import TorusQuadraticHeisenbergBalance
import TorusQuadraticMomentPrice

/-! # An explicit weak error estimate on arbitrary, possibly entangled inputs -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open Pair (waveDen waveNum gain)

namespace Heisenberg

/-- The Bogoliubov prediction with the initial ladders at the same cutoff. -/
def prediction (s c : ℝ) (i : Site) (b : Bool) (N : ℕ) (x y : Space) (t : ℝ) : ℂ :=
  conj (waveDen (gain s c i) t)/2 * ⟪x,annihilation (.inr (i,b)) N y⟫_ℂ +
    waveNum (gain s c i) t/2 * ⟪x,creation (.inr (i,!b)) N 0 y⟫_ℂ

theorem prediction_eq (s c : ℝ) (A : Finset Site) (i : Site) (b : Bool)
    (N : ℕ) (x y : Space) (t : ℝ) :
    prediction s c i b N x y t =
      conj (waveDen (gain s c i) t)/2 * lower s c A i b N x y 0 +
        waveNum (gain s c i) t/2 * conj (lower s c A i (!b) N y x 0) := by
  rw [swapped,lower]
  simp only [TorusUnitary.Path.evolve_self,prediction]

theorem estimate (hk : gain s c i ≠ 0) (b : Bool) {L : ℝ} (hL : 0 < L)
    (hl : ∀ r : ℝ, |r| ≤ a → ‖waveDen (gain s c i) r‖ ≤ L ∧ ‖waveNum (gain s c i) r‖ ≤ L)
    (hr : ∀ r : ℝ, |r| ≤ a → ‖remainder s c A i b N x y r‖ ≤ ε)
    (hr' : ∀ r : ℝ, |r| ≤ a → ‖remainder s c A i (!b) N y x r‖ ≤ ε)
    (ht : |t| ≤ a) :
    ‖lower s c A i b N x y t - prediction s c i b N x y t‖ ≤ L^2*ε*|t| := by
  have ha := balance_bound hk b hl hr hr' ht
  have hb := balance_bound hk (!b) hl hr' (by simpa only [Bool.not_not] using hr) ht
  have he : (4:ℂ) * (lower s c A i b N x y t - prediction s c i b N x y t) =
      conj (waveDen (gain s c i) t) *
        (balance s c A i b N x y t - 2 * lower s c A i b N x y 0) +
      waveNum (gain s c i) t *
        conj (balance s c A i (!b) N y x t - 2 * lower s c A i (!b) N y x 0) := by
    rw [prediction_eq s c A,mul_sub,reconstruct,map_sub,map_mul,map_ofNat]
    ring
  apply (mul_le_mul_iff_right₀ (show 0 < (4:ℝ) by norm_num)).mp
  have h4 : ‖(4:ℂ)‖ = (4:ℝ) := by norm_num
  conv_lhs => rw [← h4,← norm_mul,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  refine (add_le_add (mul_le_mul (hl t ht).1 ha (norm_nonneg _) hL.le)
    (mul_le_mul (hl t ht).2 hb (norm_nonneg _) hL.le)).trans_eq ?_
  ring

theorem remainder_bound (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ M > (0:ℝ), ∀ N : ℕ, 8 ≤ N → ∀ i ∈ A, ∀ (b : Bool) (x y : Space) (t : ℝ),
      |t| ≤ a → ‖remainder s c A i b N x y t‖ ≤
        M * ‖W N x‖ * ‖W N y‖ / Real.sqrt ((N:ℝ)+1) := by
  obtain ⟨D,hD,hd⟩ := defect_weight s c A a
  obtain ⟨C,hC,hg⟩ := W_growth s c A a
  refine ⟨D*C^2,by positivity,fun N hn i hi b x y t ht => ?_⟩
  have h0 : |(0:ℝ)| ≤ a := by rw [abs_zero]; exact (abs_nonneg _).trans ht
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt ((N:ℝ)+1))).mpr
  refine (hd N hn i hi b t ht _ _).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hg N 0 t h0 ht x) hD.le)
    (hg N 0 t h0 ht y) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- No cap assumption. The right side is uniform for inputs with uniformly
bounded second particle moments. -/
theorem weighted (a : ℝ) (hi : i ∈ A) (hk : gain s c i ≠ 0) :
    ∃ C > (0:ℝ), ∀ N : ℕ, 8 ≤ N → ∀ (b : Bool) (x y : Space) (t : ℝ), |t| ≤ a →
      ‖lower s c A i b N x y t - prediction s c i b N x y t‖ ≤
        C * |t| * ‖W N x‖ * ‖W N y‖ / Real.sqrt ((N:ℝ)+1) := by
  obtain ⟨L,hL,hl⟩ := waves_bound hk a
  obtain ⟨M,hM,hm⟩ := remainder_bound s c A a
  refine ⟨L^2*M,by positivity,fun N hN b x y t ht => ?_⟩
  have h := hm N hN i hi (!b) y x
  rw [mul_right_comm M ‖W N y‖] at h
  exact (estimate hk b hL hl (hm N hN i hi b x y) h ht).trans_eq (by ring)

#print axioms estimate
#print axioms remainder_bound
#print axioms weighted
end Heisenberg

end ADM.Quantum.Osgood.Quadratic
