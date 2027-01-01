import VolumeDensity
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A positive inner product obstruction on the test domain

Allow null vectors and even non-injective realization in an arbitrary
complex inner product space. Symmetry of the spatial constraints alone
then makes *every* smeared determinant null. No assumption on a measure,
a cosmological term or symmetry of a normal generator is needed.
-/
noncomputable section
open Electric FieldTest
open scoped InnerProductSpace ComplexConjugate

namespace FieldTest
variable {V K : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def formSymmetric (J : V →ₗ[ℂ] K) (A : Module.End ℂ V) :=
  ∀ v w, ⟪J (A v), J w⟫_ℂ = ⟪J v, J (A w)⟫_ℂ

variable {J : V →ₗ[ℂ] K} {A : Module.End ℂ V}

theorem null_stable (hs : formSymmetric J A) {v : V} (h : J v = 0) : J (A v) = 0 := by
  have he := hs v (A v)
  rw [h, inner_zero_left] at he
  exact inner_self_eq_zero.mp he

theorem imaginary_null (hs : formSymmetric J A) {v : V} {c : ℂ}
    (hv : A v = c • v) (hc : conj c ≠ c) : J v = 0 := by
  have he := hs v v
  rw [hv, map_smul, inner_smul_left, inner_smul_right] at he
  exact inner_self_eq_zero.mp ((mul_eq_mul_right_iff.mp he).resolve_left hc)

theorem twice_zero {v : K} (h : v + v = 0) : v = 0 :=
  (smul_eq_zero.mp ((two_smul ℂ v).trans h)).resolve_left (by norm_num)

theorem coupled_null (hs : formSymmetric J A) {v w : V}
    (hv : A v = -Complex.I • w) (hw : A w = -Complex.I • v) : J v = 0 ∧ J w = 0 := by
  have plus := imaginary_null hs
    (show A (v+w) = -Complex.I • (v+w) by rw [map_add, hv, hw, smul_add, add_comm])
    (by intro h; have hh := congrArg Complex.im h; norm_num at hh)
  have minus := imaginary_null hs
    (show A (v-w) = Complex.I • (v-w) by rw [map_sub, hv, hw]; module)
    (by intro h; have hh := congrArg Complex.im h; norm_num at hh)
  rw [map_add, add_eq_zero_iff_eq_neg] at plus
  rw [map_sub, sub_eq_zero] at minus
  rw [minus] at plus
  have h : J w = 0 := twice_zero (eq_neg_iff_add_eq_zero.mp plus)
  exact ⟨minus.trans h,h⟩
end FieldTest

namespace TorusSpace

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

def weight (f : R) := test (integral.potentialTerm f)
def field (h : R) : Vec R := ![h,0,0]
def diff (h : R) := momentum (chart.spatial (field h))

theorem weight_ev (f : R) (e : chart.Triad) : (weight f).val e = (integral.rate f e : ℂ) := rfl

theorem weight_add (f g : R) : weight (f+g) = weight f + weight g := by
  apply Subtype.ext
  funext e
  simp [weight_ev, Electric.Chart.Integral.rate, add_mul]

theorem weight_neg (f : R) : weight (-f) = -weight f := by
  apply Subtype.ext
  funext e
  simp [weight_ev, Electric.Chart.Integral.rate]
  erw [neg_mul f (chart.det e), map_neg, Complex.ofReal_neg]

theorem shift_weight (h f : R) :
    diff h (weight f) = Complex.I • weight (chart.lapse (field h) f) := by
  apply Subtype.ext
  funext e
  change -Complex.I * (act (chart.spatial (field h)) (test (integral.potentialTerm f))).val e =
    Complex.I * (integral.potentialTerm _).ev e
  rw [act_test, integral.potential_spatial, neg_mul_neg]

theorem advect (h f : R) :
    chart.lapse (field h) f = h * chart.d 0 f - f * chart.d 0 h := by
  simp [Electric.Chart.lapse, field, Electric.Chart.div, Electric.Chart.dir, Fin.sum_univ_three]

theorem coupled :
    diff (sn 0) (weight 1) = -Complex.I • weight (cs 0) ∧
    diff (sn 0) (weight (cs 0)) = -Complex.I • weight 1 := by
  have hs : chart.lapse (field (sn 0)) (cs 0) = -1 := by
    rw [advect, d_cs, d_sn, if_pos rfl, if_pos rfl]
    have lemma1 {S : Type} [CommRing S] (a b : S) (h : a^2 + b^2 = 1) :
        a * -a - b * b = -1 := by linear_combination -h
    exact lemma1 _ _ (circle 0)
  have h1 : chart.lapse (field (sn 0)) 1 = -cs 0 := by simp [advect, d_sn]
  rw [shift_weight, shift_weight, hs, h1, weight_neg, weight_neg,
    smul_neg, smul_neg]
  exact ⟨(neg_smul Complex.I (weight (cs 0))).symm, (neg_smul Complex.I (weight 1)).symm⟩

theorem generate (f : R) :
    chart.lapse (field (f * sn 0)) (cs 0) + chart.lapse (field (-(f * cs 0))) (sn 0) =
      -(f + f) := by
  simp only [advect, Derivation.leibniz, map_neg, smul_eq_mul, d_sn, d_cs, if_true]
  have lemma2 {S : Type} [CommRing S] (a b x y : S) (h : a^2+b^2 = 1) :
      x * a * -a - b * (x * b + a * y) +
        (-(x*b) * b - a * -(x * -a + b*y)) = -(x+x) := by
    linear_combination (-2*x) * h
  exact lemma2 _ _ f (chart.d 0 f) (circle 0)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {J : Wave chart.Triad →ₗ[ℂ] K}

theorem kill_next {h f : R} (hs : formSymmetric J (diff h)) (hn : J (weight f) = 0) :
    J (weight (chart.lapse (field h) f)) = 0 := by
  have he := null_stable hs hn
  rw [shift_weight, map_smul] at he
  exact (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero

theorem all_null (hs : ∀ h, formSymmetric J (diff h)) (f : R) : J (weight f) = 0 := by
  obtain ⟨h1,hc⟩ := coupled_null (hs (sn 0)) coupled.1 coupled.2
  have hn := kill_next (hs (cs 0)) h1
  rw [show chart.lapse (field (cs 0)) 1 = sn 0 by simp [advect, d_cs]] at hn
  have he := congrArg (fun g => J (weight g)) (generate f)
  dsimp only at he
  rw [weight_add, map_add, kill_next (hs _) hc, kill_next (hs _) hn,
    weight_neg, weight_add, map_neg, map_add, zero_add] at he
  exact twice_zero (neg_eq_zero.mp he.symm)

theorem no_faithful (hs : ∀ h, formSymmetric J (diff h)) : ¬Function.Injective J := by
  intro hJ
  have h := hJ ((all_null hs 1).trans (map_zero J).symm)
  have he := congrArg (fun v : Wave chart.Triad => v.val (Turning.frame 1 1)) h
  change (integral.rate 1 (Turning.frame 1 1) : ℂ) = 0 at he
  change (avg (1 * chart.det (Turning.frame 1 1)) : ℂ) = 0 at he
  rw [one_mul, Turning.det, avg_scalar, one_mul, Complex.ofReal_one] at he
  exact one_ne_zero he

#print axioms FieldTest.coupled_null
#print axioms shift_weight
#print axioms all_null
#print axioms no_faithful
end TorusSpace
