import GravOrderedPositive

/-! Real and complex polynomials on the variance–Chern half-plane. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open Polynomial HalfFock.Moments MeasureTheory
open scoped NNReal CompactlySupported
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1300000


abbrev RealPoly := Polynomial ℝ[X]

def atR (x : K) : RealPoly →+* ℝ :=
  (evalRingHom (x.1:ℝ)).comp (evalRingHom (C x.2))

theorem atR_def (x : K) (p : RealPoly) : atR x p = (p.eval (C x.2)).eval (x.1:ℝ) := rfl

theorem atR_smul (c : ℝ) (p : RealPoly) (x : K) : atR x (c • p) = c * atR x p := by
  rw [atR_def,eval_smul,eval_smul,smul_eq_mul]; rfl

theorem atR_monomial (m j : ℕ) (x : K) :
    atR x (monomial j (X^m)) = x.2^j * (x.1:ℝ)^m := by
  rw [atR_def,eval_monomial,eval_mul,eval_pow,eval_pow,eval_X,eval_C,mul_comm]

theorem atR_continuous (p : RealPoly) : Continuous (fun x : K => atR x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial j q =>
    simp only [atR_def,eval_monomial,eval_mul,eval_pow,eval_C]
    exact (q.continuous.comp (NNReal.continuous_coe.comp continuous_fst)).mul
      (continuous_snd.pow j)

theorem atR_ext {p q : RealPoly} (he : ∀ x : K, atR x p = atR x q) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (C_injective (R := ℝ))).mono
  rintro _ ⟨w,rfl⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ici_infinite (0 : ℝ)).mono
  intro t ht
  exact he (⟨t,ht⟩,w)

def complexify : RealPoly →+* Bivariate := Polynomial.mapRingHom liftR

theorem complexify_mono (m j : ℕ) :
    complexify (monomial j (X ^ m)) = monomial j (X ^ m) := by
  change (monomial j (X ^ m)).map liftR = _
  rw [map_monomial,map_pow liftR,liftR_X]

theorem complexify_smul (c : ℝ) (p : RealPoly) :
    complexify (c • p) = (c:ℂ) • complexify p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [smul_add,map_add,hp,hq,map_add,smul_add]
  | monomial j q =>
    rw [smul_monomial,smul_eq_C_mul]
    change (monomial j (C c * q)).map liftR = (c:ℂ) • (monomial j q).map liftR
    rw [map_monomial,map_monomial,map_mul liftR,liftR_C,C_mul',smul_monomial]

theorem value_complexify (p : RealPoly) (x : K) :
    value (complexify p) x = ↑(atR x p) := by
  rw [value,atR_def,← liftR_eval,← liftR_C]
  change ((p.map liftR).eval (liftR (C x.2))).eval _ = _
  rw [eval_map,eval₂_hom]

def realPart (L : Bivariate →ₗ[ℂ] ℂ) : RealPoly →ₗ[ℝ] ℝ where
  toFun p := (L (complexify p)).re
  map_add' _ _ := by rw [map_add,map_add,Complex.add_re]
  map_smul' c p := by rw [complexify_smul,map_smul]; simp

def OnK (p : RealPoly) : Prop := ∀ x : K, 0 ≤ atR x p

theorem OnPlane.real_nonnegative {L : Bivariate →ₗ[ℂ] ℂ} (h : OnPlane L)
    (p : RealPoly) (hp : OnK p) : Nonnegative (L (complexify p)) := by
  apply h
  intro x
  rw [value_complexify]
  exact ⟨rfl,hp x⟩

theorem cushion (p : RealPoly) (x : K) : |atR x p| ≤ atR x (1+p^2) := by
  rw [map_add,map_one,map_pow]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (atR x p + 1)],
    by nlinarith [sq_nonneg (atR x p - 1)]⟩

theorem cushion_positive (p : RealPoly) : OnK (1+p^2) :=
  fun x => (abs_nonneg _).trans (cushion p x)

theorem cushioned_positive (p : RealPoly) : OnK ((1+p^2)+p) := by
  intro x
  rw [map_add]
  exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (cushion p x))

theorem OnPlane.real_value {L : Bivariate →ₗ[ℂ] ℂ} (h : OnPlane L)
    (p : RealPoly) : L (complexify p) = ↑(realPart L p) := by
  have he := (h.real_nonnegative _ (cushioned_positive p)).1
  rw [map_add,map_add,Complex.add_im,(h.real_nonnegative _ (cushion_positive p)).1,zero_add] at he
  exact Complex.ext rfl he

#print axioms atR_ext
#print axioms OnPlane.real_value
end ADM.Quantum.GravStationary.Ordered
