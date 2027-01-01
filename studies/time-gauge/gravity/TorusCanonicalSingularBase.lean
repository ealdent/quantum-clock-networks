import TorusCanonicalMeter
import TorusCanonicalPhysical
import TorusQuadraticSingular
import TorusGravitonWedgeBase

/-! A weak coefficient consequence of a calibrated pair initially in its vacuum. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

/-- A uniform lower bound for the one-pair to vacuum probability ratio. -/
def price (s c : ℝ) (i : Site) : ℝ := 1 / (1 + 4 * (gain s c i)^2)

theorem price_pos (s c : ℝ) (i : Site) : 0 < price s c i := by
  unfold price
  positivity

/-- Only two occupations per pair are compared. No total number domain is
required of a vector satisfying this inequality. -/
def Prepared (s c : ℝ) (i : Site) (y : Space) : Prop :=
  ∀ μ ∈ quiet {i}, price s c i * ‖y μ‖^2 ≤ ‖y (left i ::ₘ right i ::ₘ μ)‖^2

theorem sends (d t : ℝ) :
    ‖sendA d t‖^2 = 1 + ‖sendB d t‖^2 ∧ (d/2)^2 ≤ ‖sendB d t‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simp [sendA,sendB,-Complex.ofReal_exp]
  constructor
  all_goals have he := Real.exp_add (-t) t
  all_goals rw [neg_add_cancel,Real.exp_zero] at he
  all_goals nlinarith [sq_nonneg (Real.exp (-t) - Real.exp t)]

theorem ratio_bound {k t : ℝ} (hk : k ≠ 0) :
    ‖sendA (-(1/k)) (-t)‖^2 ≤ (1+4*k^2)*‖sendB (-(1/k)) (-t)‖^2 := by
  obtain ⟨ha,hb⟩ := sends (-(1/k)) (-t)
  rw [ha,add_mul,one_mul,add_comm]
  exact add_le_add_left (by
    calc
      (1:ℝ) = 4*k^2 * (-(1/k)/2)^2 := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)) _

theorem lower_zero (hx : regular x) (hv : ∀ μ, left i ∈ μ → x μ = 0) :
    fullAnnihilate (left i) x = 0 := by
  obtain ⟨_,hx⟩ := hx
  refine lp.ext (funext fun μ => ?_)
  rw [fullAnnihilate_apply _ hx,hv _ (Multiset.mem_cons_self _ _),mul_zero]
  rfl

theorem pair_zero (hu : Admissible U)
    (hr : Row U i (sendA (1/gain s c i) t) (sendB (1/gain s c i) t)) (hx : regular x)
    (hv : ∀ μ, left i ∈ μ → x μ = 0) :
    sendA (-(1/gain s c i)) (-t) • fullAnnihilate (left i) (U x) +
    sendB (-(1/gain s c i)) (-t) • fullCreate (right i) (U x) = 0 := by
  have hz := (send_inv hr hu).lower true (U x) ((hu.domain _).mpr hx)
  rw [LinearIsometryEquiv.symm_apply_apply,show (.inr (i,true) : AllMode) = left i from rfl,
    lower_zero hx hv] at hz
  exact U.symm.injective (hz.symm.trans (map_zero U.symm).symm)


theorem prepared (hc : c ≠ 0) (hu : Admissible U)
    (hr : Row U i (sendA (1/gain s c i) t) (sendB (1/gain s c i) t))
    (hx : regular x) (hv : ∀ μ, left i ∈ μ → x μ = 0) :
    Prepared s c i (U x) := by
  intro μ hμ
  obtain ⟨hl,hrr⟩ := (Singular.quiet_singleton i μ).mp hμ
  obtain ⟨_,hy⟩ := (hu.domain x).mpr hx
  have g := congrArg (fun y : Space => y (right i ::ₘ μ)) (pair_zero hu hr hx hv)
  change (_ + _ : Space) (right i ::ₘ μ) = (0 : ℂ) at g
  simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    fullAnnihilate_apply _ hy,fullCreate_cons _ hy] at g
  have hμ' : left i ∉ right i ::ₘ μ := by simp [Pair.distinct,hl]
  rw [Multiset.count_eq_zero_of_notMem hμ',Multiset.count_eq_zero_of_notMem hrr] at g
  simp only [Nat.cast_zero,zero_add,Real.sqrt_one,Complex.ofReal_one,one_mul] at g
  have e := congrArg (fun z : ℂ => ‖z‖^2) (eq_neg_of_add_eq_zero_left g)
  simp only [norm_mul,norm_neg,mul_pow] at e
  have hk := Pair.gain_ne hc s i
  have hb : 0 < ‖sendB (-(1/gain s c i)) (-t)‖^2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr (div_ne_zero one_ne_zero hk))
      (by norm_num : (2:ℝ) ≠ 0))) (sends _ _).2
  unfold price
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hb
  rw [←e]
  exact (mul_le_mul_of_nonneg_right (ratio_bound (t:=t) hk) (sq_nonneg _)).trans_eq (by ring)

#print axioms prepared
#print axioms ratio_bound
#print axioms pair_zero

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
