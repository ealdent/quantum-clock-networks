import SplitClockMass

/-! # The normalized Hermite test family has an asymptotically diagonal Gram matrix -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}
open Escape Hermite
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ → Type} [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
    {J : Poly β κ → H} {T : ∀ j, H →ₗ[ℂ] K j}

def unitRung (J : Poly β κ → H) (B : ℕ → Op β κ) (V : ℝ) (u : Poly β κ) (k j : ℕ) : H :=
  (Real.sqrt (Hermite.weight V k):ℂ)⁻¹ • J (rung (B j) V u k)

theorem normalized_pair (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (hp : 0 < V) (u : Poly β κ) (k l : ℕ) :
    Tendsto (fun j => ‖⟪unitRung J B V u k j,unitRung J B V u l j⟫_ℂ‖) atTop
      (𝓝 (if k = l then ‖J u‖^2 else 0)) := by
  simp only [unitRung,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal]
  have hi := ((pairings hJ h hs u k l).const_mul (Real.sqrt (Hermite.weight V k):ℂ)⁻¹).const_mul
    (Real.sqrt (Hermite.weight V l):ℂ)⁻¹
  by_cases he : k=l
  · subst l
    have hw := weight_pos hp k
    simp only [↓reduceIte] at hi ⊢
    rw [←mul_assoc,←sq,inv_pow,←Complex.ofReal_pow,Real.sq_sqrt hw.le,
      Complex.ofReal_mul,inv_mul_cancel_left₀ (by exact_mod_cast hw.ne')] at hi
    simpa using hi.norm
  · simpa only [if_neg he,mul_zero,norm_zero] using hi.norm

theorem row_limit (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (hp : 0 < V) (u : Poly β κ) {m : ℕ} (k : Fin m) :
    Tendsto (fun j => ∑ l : Fin m, ‖⟪unitRung J B V u k j,unitRung J B V u l j⟫_ℂ‖)
      atTop (𝓝 (‖J u‖^2)) := by
  have he := tendsto_finset_sum univ (fun (l : Fin m) _ => normalized_pair hJ h hs hp u k l)
  simpa only [Fin.val_inj,sum_ite_eq,mem_univ,↓reduceIte] using he

#print axioms normalized_pair
#print axioms row_limit

end ADM.Split.Clock
