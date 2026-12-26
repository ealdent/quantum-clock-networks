import Formal.RingScore
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Independent continuous uniform station phases. The proof uses product
Haar probability and invariance under changing a single station phase.
It applies to any cyclic order of the sensing edges.
-/
noncomputable section
namespace RingHaar
open MeasureTheory Measure

scoped instance : MeasurableSpace Circle := borel _
scoped instance : BorelSpace Circle := ⟨rfl⟩

def full : TopologicalSpace.PositiveCompacts Circle := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
abbrev uniform : Measure Circle := haarMeasure full
instance : IsProbabilityMeasure uniform := ⟨haarMeasure_self⟩

abbrev prior (E : Type*) [Fintype E] : Measure (E → Circle) := Measure.pi fun _ => uniform

/-- Index each oriented edge by its initial station. -/
structure Ring (E : Type*) where
  next : Equiv.Perm E
  cyclic : ∀ i j, ∃ n : ℕ, next^[n] i = j

variable {E : Type*} [Fintype E] [DecidableEq E] (R : Ring E)

def edge (z : E → Circle) (i : E) := z i / z (R.next i)

omit [DecidableEq E] in
theorem closure (z : E → Circle) : ∏ i, edge R z i = 1 := by
  rw [show (∏ i, edge R z i) = _ from Finset.prod_div_distrib z (fun i => z (R.next i)),
    Equiv.prod_comp,div_self']

def harmonic (g : E → ℤ) (z : E → Circle) := ∏ i, (edge R z i) ^ g i

omit [DecidableEq E] in
theorem harmonic_station (g : E → ℤ) (z : E → Circle) :
    harmonic R g z = ∏ i, z i ^ (g i - g (R.next.symm i)) := by
  simp only [harmonic,edge,mul_zpow,inv_zpow,zpow_sub,div_eq_mul_inv,Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]
  have h := Equiv.prod_comp R.next (fun i => z i ^ g (R.next.symm i))
  simp only [Equiv.symm_apply_apply] at h
  rw [h]

omit [DecidableEq E] in
theorem harmonic_mul (g : E → ℤ) (z w : E → Circle) :
    harmonic R g (z*w) = harmonic R g z * harmonic R g w := by
  simp only [harmonic_station,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]

omit [DecidableEq E] in
theorem harmonic_continuous (g : E → ℤ) :
    Continuous (fun z => (harmonic R g z : ℂ)) := by
  have h : Continuous (harmonic R g) := by unfold harmonic edge; fun_prop
  exact h.subtype_val

omit [DecidableEq E] in
theorem harmonic_integrable (g : E → ℤ) :
    Integrable (fun z => (harmonic R g z : ℂ)) (prior E) :=
  (harmonic_continuous R g).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem distinguish (n : ℤ) (h : n ≠ 0) : ∃ z : Circle, z^n ≠ 1 := by
  let t := Real.pi / n
  have e := map_zsmul Circle.expHom n t
  rw [zsmul_eq_mul] at e
  have d : (Circle.exp t)^n = Circle.exp (n*t) := congrArg Additive.toMul e.symm
  rw [show (n:ℝ)*t = Real.pi from mul_div_cancel₀ _ (by exact_mod_cast h)] at d
  exact ⟨Circle.exp t, d.trans_ne Circle.exp_pi_ne_one⟩

theorem detect (g : E → ℤ) (h : ¬∀ i j, g i = g j) :
    ∃ z : E → Circle, harmonic R g z ≠ 1 := by
  have diff : ∃ i, g i - g (R.next.symm i) ≠ 0 := by
    by_contra! e
    apply h
    intro i j
    obtain ⟨n,rfl⟩ := R.cyclic i j
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', sub_eq_zero.mp (e (R.next (R.next^[n] i))),
        Equiv.symm_apply_apply]
      exact ih
  obtain ⟨i,ne⟩ := diff
  obtain ⟨x,hx⟩ := distinguish _ ne
  let z (j) := if j = i then x else 1
  refine ⟨z,?_⟩
  rw [harmonic_station,Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
    (by intro j _ hj; simp [z,hj])]
  simpa only [z,if_true] using hx

theorem vanishing (g : E → ℤ) (h : ¬∀ i j, g i = g j) :
    (∫ z, (harmonic R g z : ℂ) ∂prior E) = 0 := by
  obtain ⟨p,ne⟩ := detect R g h
  have eq := integral_mul_left_eq_self (μ := prior E) (fun z => (harmonic R g z : ℂ)) p
  simp only [harmonic_mul,Circle.coe_mul,integral_const_mul] at eq
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,eq,sub_self] :
    ((harmonic R g p : ℂ) - 1) * (∫ z, (harmonic R g z : ℂ) ∂prior E) = 0)).resolve_left
    (sub_ne_zero.mpr (fun e => ne (Circle.coe_eq_one.mp e)))

end RingHaar
