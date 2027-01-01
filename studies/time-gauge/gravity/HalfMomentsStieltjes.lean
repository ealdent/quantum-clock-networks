import HalfMomentsPositive
import HalfMomentsCone
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Stieltjes positivity is sufficient

An elementary one-variable argument converts the two Hankel tests to
positivity on every polynomial nonnegative for real variance ≥ 0.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open Polynomial Variance
open scoped ComplexConjugate
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1200000

theorem Nonnegative.add {a b : ℂ} (ha : Nonnegative a) (hb : Nonnegative b) :
    Nonnegative (a+b) :=
  ⟨by simp [ha.1,hb.1],add_nonneg ha.2 hb.2⟩

theorem Nonnegative.scale {a : ℂ} (ha : Nonnegative a) {m : ℝ} (hm : 0 ≤ m) :
    Nonnegative ((m : ℂ)*a) :=
  ⟨by simp [ha.1],by simpa using mul_nonneg hm ha.2⟩

def liftR : ℝ[X] →+* ℂ[X] := Polynomial.mapRingHom Complex.ofRealHom

theorem liftR_X : liftR X = X := map_X Complex.ofRealHom
theorem liftR_C (m : ℝ) : liftR (C m) = C (m : ℂ) := map_C Complex.ofRealHom

theorem liftR_eval (p : ℝ[X]) (t : ℝ) : (liftR p).eval (t : ℂ) = ↑(p.eval t) := by
  change (p.map Complex.ofRealHom).eval (Complex.ofRealHom t) = Complex.ofRealHom (p.eval t)
  rw [eval_map,eval₂_hom]

theorem liftR_square (p : ℝ[X]) : square (liftR p) = (liftR p)^2 := by
  have h : (liftR p).map (starRingEnd ℂ) = liftR p := by
    ext n
    change ((p.map Complex.ofRealHom).map (starRingEnd ℂ)).coeff n =
      (p.map Complex.ofRealHom).coeff n
    simp only [coeff_map,Complex.ofRealHom_eq_coe,Complex.conj_ofReal]
  rw [square,h,sq]

theorem exists_real {p : ℂ[X]} (h : ∀ t : ℝ, 0 ≤ t → Nonnegative (p.eval (t : ℂ))) :
    ∃ q : ℝ[X], liftR q = p ∧ OnRay q := by
  have he : p.map (starRingEnd ℂ) = p := by
    apply square_ext
    intro x
    have hc := Complex.conj_eq_iff_im.mpr (h (x^2) (sq_nonneg x)).1
    rw [Complex.ofReal_pow] at hc
    rw [eval_map]
    convert (eval₂_hom (p := p) (starRingEnd ℂ) ((x : ℂ)^2)).trans hc using 2
    simp
  have hm : p ∈ lifts Complex.ofRealHom := by
    apply (lifts_iff_coeff_lifts p).mpr
    intro n
    have hh := congrArg (fun f : ℂ[X] => f.coeff n) he
    simp only [coeff_map] at hh
    obtain ⟨x,hx⟩ := Complex.conj_eq_iff_real.mp hh
    exact ⟨x,hx.symm⟩
  obtain ⟨q,hq⟩ := (mem_lifts p).mp hm
  change liftR q = p at hq
  refine ⟨q,hq,fun t ht => ?_⟩
  have ht' := (h t ht).2
  rwa [← hq,liftR_eval,Complex.ofReal_re] at ht'

variable {r : ℂ[X] →ₗ[ℂ] ℂ}

private def Good (r : ℂ[X] →ₗ[ℂ] ℂ) (p : ℝ[X]) :=
  ∀ b : ℝ[X], Nonnegative (r ((liftR b)^2 * liftR p)) ∧
    Nonnegative (r (X * ((liftR b)^2 * liftR p)))

private theorem Good.const (H : Stieltjes r) {m : ℝ} (hm : 0 ≤ m) : Good r (C m) := by
  intro b
  obtain ⟨h₁,h₂⟩ := H (liftR b)
  rw [liftR_square] at h₁ h₂
  rw [liftR_C,mul_comm _ (C _),mul_left_comm X,C_mul',C_mul',
    map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact ⟨h₁.scale hm,h₂.scale hm⟩

private theorem Good.add {p q : ℝ[X]} (hp : Good r p) (hq : Good r q) : Good r (p+q) := by
  intro b
  simp only [map_add,mul_add]
  exact ⟨(hp b).1.add (hq b).1,(hp b).2.add (hq b).2⟩

private theorem Good.shift {p : ℝ[X]} (hp : Good r p) : Good r (X*p) := by
  intro b
  rw [map_mul liftR,liftR_X,mul_left_comm _ X]
  refine ⟨(hp b).2,?_⟩
  have he := (hp (X*b)).1
  rw [map_mul liftR,liftR_X,mul_pow,sq X,mul_assoc,mul_assoc] at he
  exact he

private theorem Good.square_mul {p : ℝ[X]} (hp : Good r p) (u : ℝ[X]) : Good r (u^2*p) := by
  intro b
  rw [map_mul liftR,map_pow liftR,← mul_assoc ((liftR b)^2),← mul_pow,← map_mul liftR]
  exact hp (b*u)

private theorem Stieltjes.good (H : Stieltjes r) (p : ℝ[X]) (hp : OnRay p) : Good r p := by
  induction e₀ : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · rw [h0] at e₀
      have h := hp 0 le_rfl
      rw [eq_C_of_natDegree_eq_zero e₀,eval_C] at h
      rw [eq_C_of_natDegree_eq_zero e₀]
      exact Good.const H h
    obtain ⟨m,hm,q,hq,hq',e⟩ := hp.decompose (by omega)
    have hi := ih q.natDegree (by omega) q hq' rfl
    rcases e with e | ⟨a,e⟩
    · rw [e]
      exact (Good.const H hm).add hi.shift
    rw [e]
    exact (Good.const H hm).add (hi.square_mul (X-C a))

theorem Stieltjes.real_nonneg (H : Stieltjes r) (p : ℝ[X]) (hp : OnRay p) :
    Nonnegative (r (liftR p)) := by
  simpa using (H.good p hp 1).1

theorem Stieltjes.nonneg (H : Stieltjes r) (p : ℂ[X])
    (hp : ∀ t : ℝ, 0 ≤ t → Nonnegative (p.eval (t : ℂ))) : Nonnegative (r p) := by
  obtain ⟨q,rfl,hq⟩ := exists_real hp
  exact H.real_nonneg q hq

theorem positive_iff (r : ℂ[X] →ₗ[ℂ] ℂ) : Positive (r.comp poly) ↔ Stieltjes r := by
  refine ⟨stieltjes_of_positive,fun H p => H.nonneg _ ?_⟩
  intro t ht
  rw [poly_sqrt _ ht,moment_sq]
  exact ⟨rfl, sq_nonneg _⟩

theorem classification (ℓ : P →ₗ[ℂ] ℂ) :
    Invariant ℓ ∧ Positive ℓ ↔ ∃! r : ℂ[X] →ₗ[ℂ] ℂ, Stieltjes r ∧ r.comp poly = ℓ := by
  constructor
  · rintro ⟨hi,hp⟩
    obtain ⟨r,hr,hu⟩ := factor ℓ hi
    exact ⟨r,⟨(positive_iff r).mp (hr.symm ▸ hp),hr⟩,fun s hs => hu _ hs.2⟩
  rintro ⟨r,⟨hr,rfl⟩,_⟩
  exact ⟨fun X p => by rw [LinearMap.comp_apply,poly_D,map_zero],(positive_iff _).mpr hr⟩

#print axioms Stieltjes.real_nonneg
#print axioms positive_iff
#print axioms classification
end ADM.Quantum.HalfFock.Moments
