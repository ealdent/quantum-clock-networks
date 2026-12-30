import GravOrderedMeasure

/-! Complex polynomial amplitudes are determined by all mixed moments. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open Polynomial HalfFock.Moments MeasureTheory
open scoped NNReal CompactlySupported
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1300000


/-- The case m = j = 0 includes finiteness of the mass. -/
def MixedMoments (μ : Measure K) : Prop :=
  ∀ m j : ℕ, Integrable (fun x : K => x.2^j * (x.1:ℝ)^m) μ

variable {μ ν : Measure K}

theorem MixedMoments.finite (h : MixedMoments μ) : IsFiniteMeasure μ := by
  have ht := h 0 0
  simp only [pow_zero,one_mul,integrable_const_iff,one_ne_zero,false_or] at ht
  exact ht

theorem MixedMoments.polynomial (h : MixedMoments μ) (p : Bivariate) :
    Integrable (value p) μ := by
  change Integrable (fun x => value p x) μ
  induction p using bi_induction with
  | mono m j =>
    simp only [value_monomial,← Complex.ofReal_pow,← Complex.ofReal_mul]
    exact Integrable.ofReal (𝕜 := ℂ) (h m j)
  | add p q hp hq => simp only [value_add]; exact hp.add hq
  | smul c p hp => simp only [value_smul]; exact hp.const_mul c

def integrate (h : MixedMoments μ) : Bivariate →ₗ[ℂ] ℂ where
  toFun p := ∫ x, value p x ∂μ
  map_add' p q := by
    simp only [value_add]
    exact integral_add (h.polynomial p) (h.polynomial q)
  map_smul' c p := by
    simp only [value_smul,smul_eq_mul,RingHom.id_apply]
    exact integral_const_mul _ _

theorem integrate_monomial (h : MixedMoments μ) (m j : ℕ) :
    integrate h (monomial j (X^m)) = ↑(∫ x : K, x.2^j * (x.1:ℝ)^m ∂μ) := by
  change (∫ x, value (monomial j (X^m)) x ∂μ) = _
  simp only [value_monomial,← Complex.ofReal_pow,← Complex.ofReal_mul,integral_complex_ofReal]

theorem ext_monomial {L F : Bivariate →ₗ[ℂ] ℂ}
    (he : ∀ m j : ℕ, L (monomial j (X^m)) = F (monomial j (X^m))) : L = F := by
  ext1 p
  induction p using bi_induction with
  | mono m j => exact he m j
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | smul c p hp => rw [map_smul,map_smul,hp]

theorem OnPlane.represent {L : Bivariate →ₗ[ℂ] ℂ} (hL : OnPlane L) :
    ∃ (μ : Measure K) (h : MixedMoments μ), integrate h = L := by
  obtain ⟨μ,hm⟩ := haviland (realPart L) (fun p hp => (hL.real_nonnegative p hp).2)
  have hmon (m j : ℕ) := hm (monomial j (X^m))
  simp only [atR_monomial] at hmon
  refine ⟨μ,fun m j => (hmon m j).1,ext_monomial fun m j => ?_⟩
  rw [integrate_monomial,(hmon m j).2,← hL.real_value,complexify_mono]

theorem integrate_eq_iff (h : MixedMoments μ) (k : MixedMoments ν) :
    integrate h = integrate k ↔ ∀ m j : ℕ,
      (∫ x : K, x.2^j * (x.1:ℝ)^m ∂μ) = ∫ x : K, x.2^j * (x.1:ℝ)^m ∂ν := by
  constructor
  · intro he m j
    have hu := LinearMap.congr_fun he (monomial j (X^m))
    rwa [integrate_monomial,integrate_monomial,Complex.ofReal_inj] at hu
  exact fun he => ext_monomial fun m j => by rw [integrate_monomial,integrate_monomial,he m j]

#print axioms OnPlane.represent
#print axioms integrate_eq_iff
end ADM.Quantum.GravStationary.Ordered
