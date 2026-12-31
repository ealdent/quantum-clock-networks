import TorusCanonicalSingularVacuum

/-! Exact coefficients on a calibrated pair. Adding the two annihilation
equations cancels their occupation-dependent square-root factors. -/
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

open AntiWick.Infinite (vacuum vacuum_unit)
variable {v : ↥neutral}

variable {a b : ℂ} {j k : AllMode}
open Real (sqrt)

/-- The two inverse-row equations for a site originally in the vacuum. -/
def Equations (i : Site) (a b : ℂ) (y : Space) : Prop :=
  ∀ d : Bool, a • fullAnnihilate (.inr (i,d)) y +
    b • fullCreate (.inr (i,!d)) y = 0

theorem equations (h : Calibrated s c A t U) (hi : i ∈ A) (hx : regular x)
    (hv : ∀ (d : Bool) (μ : AllOcc), (.inr (i,d) : AllMode) ∈ μ → x μ = 0) :
    Equations i (sendA (-(1/gain s c i)) (-t)) (sendB (-(1/gain s c i)) (-t)) (U x) := by
  intro d
  have hh : fullAnnihilate (.inr (i,d)) x = 0 := by
    obtain ⟨_,hb⟩ := hx
    refine lp.ext (funext fun μ => ?_)
    rw [fullAnnihilate_apply _ hb,hv d _ (Multiset.mem_cons_self _ _),mul_zero]
    rfl
  have hz := (send_inv (h.rows i hi) h.good).lower d (U x) ((h.good.domain _).mpr hx)
  rw [LinearIsometryEquiv.symm_apply_apply,hh] at hz
  exact U.symm.injective (hz.symm.trans (map_zero U.symm).symm)

private theorem insert_coeff (hy : regular y) (hj : j ≠ k)
    (he : a • fullAnnihilate j y + b • fullCreate k y = 0) (μ : AllOcc) :
    a * ((sqrt ((μ.count j:ℝ)+1):ℂ) * y (j ::ₘ k ::ₘ μ)) +
    b * ((sqrt ((μ.count k:ℝ)+1):ℂ) * y μ) = 0 := by
  obtain ⟨_,hy⟩ := hy
  have h := congrArg (fun x : Space => x (k ::ₘ μ)) he
  change (_ + _ : Space) (k ::ₘ μ) = (0:ℂ) at h
  simpa only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    fullAnnihilate_apply _ hy,fullCreate_cons _ hy,Multiset.count_cons_of_ne hj] using h

theorem Equations.pair (h : Equations i a b y) (hy : regular y) (μ : AllOcc) :
    a * y (left i ::ₘ right i ::ₘ μ) + b * y μ = 0 := by
  have hl := insert_coeff hy (Pair.distinct i) (h true) μ
  have hr := insert_coeff hy (Pair.distinct i).symm (h false) μ
  rw [Multiset.cons_swap (right i) (left i)] at hr
  have hn : (sqrt ((μ.count (left i):ℝ)+1):ℂ) +
      (sqrt ((μ.count (right i):ℝ)+1):ℂ) ≠ 0 := by
    rw [←Complex.ofReal_add,Complex.ofReal_ne_zero]
    positivity
  apply (mul_eq_zero.mp (show
    ((sqrt ((μ.count (left i):ℝ)+1):ℂ) + (sqrt ((μ.count (right i):ℝ)+1):ℂ)) *
    (a * y (left i ::ₘ right i ::ₘ μ) + b * y μ) = 0 by
      linear_combination hl + hr)).resolve_left hn

private theorem absent_zero (hy : regular y) (ha : a ≠ 0)
    (he : a • fullAnnihilate j y + b • fullCreate k y = 0)
    (hj : j ∈ μ) (hk : k ∉ μ) : y μ = 0 := by
  obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem hj
  have hn : k ∉ ν := fun h => hk (Multiset.mem_cons_of_mem h)
  obtain ⟨_,hy⟩ := hy
  have h := congrArg (fun x : Space => x ν) he
  change (_ + _ : Space) ν = (0:ℂ) at h
  have hr : (sqrt ((ν.count j:ℝ)+1):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simpa only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    fullAnnihilate_apply _ hy,fullCreate_absent _ hy hn,mul_zero,add_zero,
    mul_eq_zero,ha,hr,false_or] using h

theorem Equations.support (h : Equations i a b y) (hy : regular y) (ha : a ≠ 0)
    (hn : y μ ≠ 0) : left i ∈ μ ↔ right i ∈ μ :=
  ⟨fun hl => by_contra fun hr => hn (absent_zero hy ha (h true) hl hr),
    fun hr => by_contra fun hl => hn (absent_zero hy ha (h false) hr hl)⟩

#print axioms equations
#print axioms Equations.pair
#print axioms Equations.support

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
