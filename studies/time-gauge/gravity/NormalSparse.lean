import NormalSqueeze
import ShearResponse

/-! # No common domain for a heat generator and all smooth canonical probes -/
noncomputable section
namespace ADM.Quantum.NormalField
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open TorusSpace Wheeler Shear

variable {J : D →ₗ[ℂ] E} {B : Op D} {A : ℕ → Op D} {s : ℕ}

theorem sparse_decay (b : Sym J B)
    (heat : ∀ n : ℕ, move B (A n) = (((n:ℝ)^2:ℝ):ℂ) • A n)
    (ord : OrderBound J A s) (x : D) :
    ∃ K : Frequencies, ∀ j : ℕ, ((j:ℝ)+1) * (gain j (K.seq j) * ‖J (A (K.seq j) x)‖) ≤ 1 := by
  refine choose_freq (fun j n => ((j:ℝ)+1) * (gain j n * ‖J (A n x)‖) ≤ 1) ?_
  intro j
  obtain ⟨C,hC⟩ := repeated b heat ord (j+s+2) x
  filter_upwards [eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (((j:ℝ)+1)*C))] with n hn h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn'' : 0 < (n:ℝ) := by linarith
  have h' : ((j:ℝ)+1)*C ≤ (n:ℝ)^(s+2) :=
    h.trans (le_self_pow₀ hn' (by omega : s+2 ≠ 0))
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^(s+2+s) by positivity)
  calc
    _ = ((j:ℝ)+1) * ((n:ℝ)^(2*(j+s+2)) * ‖J (A n x)‖) := by
      rw [gain,show 2*(j+s+2) = 2*(j+1)+(s+2+s) by omega,pow_add]
      ring
    _ ≤ ((j:ℝ)+1) * (C*(n:ℝ)^s) :=
      mul_le_mul_of_nonneg_left (hC n hn) (by positivity)
    _ ≤ 1 * (n:ℝ)^(s+2+s) := by
      rw [← mul_assoc,one_mul,pow_add _ (s+2) s]
      exact mul_le_mul_of_nonneg_right h' (by positivity)

/-- A single smooth smearing rules out even one symmetric momentum for it.
Linearity or continuity of the map from smearings to momenta is not needed. -/
theorem no_smooth_momentum (b : Sym J B) (q : ∀ n, Sym J (A n))
    (heat : ∀ n : ℕ, move B (A n) = (((n:ℝ)^2:ℝ):ℂ) • A n)
    (ord : OrderBound J A s) {x : D} (hx : ‖J x‖ = 1) :
    ∃ f : R, ¬ ∃ P : Op D, Sym J P ∧
      ∀ n : ℕ, 0 < n → move P (A n) = (coef f n : ℂ) • (1 : Op D) := by
  obtain ⟨K,hK⟩ := sparse_decay b heat ord x
  refine ⟨slope (sparse K),?_⟩
  rintro ⟨P,hP,h⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (2*‖J (P x)‖)
  have he := weak_ccr hP (q _) hx (h (K.seq j) (K.pos j))
  have hp : 0 < gain j (K.seq j) := pow_pos (Nat.cast_pos.mpr (K.pos j)) _
  rw [sparse_coef,abs_of_pos (inv_pos.mpr hp),inv_le_iff_one_le_mul₀ hp] at he
  have hle := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (j:ℝ)+1 by positivity)
  have hhi := mul_le_mul_of_nonneg_left (hK j) (show 0 ≤ 2*‖J (P x)‖ by positivity)
  linarith only [hle,hhi,hj]

#print axioms sparse_decay
#print axioms no_smooth_momentum
end ADM.Quantum.NormalField
