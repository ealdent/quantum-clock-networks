import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-!
# Smooth cylindrical tests on an open set of jet data

The coordinates can be infinite in number. Each test uses finitely many.
Only openness along real lines is needed. All differentiations are actual
one-variable derivatives. Equality on the allowed set suffices for equality
of derivatives there, so the operators act on functions.
-/

noncomputable section
namespace JetTest

open Filter
open scoped Topology ContDiff

abbrev Space (A : Type) := A → ℝ
abbrev Vector (A : Type) := Space A → Space A

structure Patch (A : Type) where
  good : Set (Space A)
  line : ∀ {x}, x ∈ good → ∀ d : Space A, ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ good

variable {A : Type} {K : Patch A} {x : Space A}

/-- Smooth real tests, specified only where the coordinates are allowed. -/
inductive Test (K : Patch A) : (Space A → ℝ) → Prop where
  | coord (i : A) : Test K (fun x => x i)
  | const (a : ℝ) : Test K (fun _ => a)
  | add {a b} (ha : Test K a) (hb : Test K b) : Test K (fun x => a x + b x)
  | mul {a b} (ha : Test K a) (hb : Test K b) : Test K (fun x => a x * b x)
  | apply {a} (ha : Test K a) (f : ℝ → ℝ)
      (h : ∀ x ∈ K.good, ContDiffAt ℝ ∞ f (a x)) : Test K (fun x => f (a x))
  | congr {a b} (ha : Test K a) (eq : ∀ x ∈ K.good, a x = b x) : Test K b

def Field (K : Patch A) (P : Vector A) := ∀ i, Test K (fun x => P x i)

def δ (P : Vector A) (a : Space A → ℝ) (x : Space A) :=
  deriv (fun t : ℝ => a (x + t • P x)) 0

variable {a b : Space A → ℝ} {P Q R : Vector A}

theorem Test.neg (h : Test K a) : Test K (fun x => -a x) := by
  simpa using (Test.const (-1)).mul h

theorem Test.sub (h : Test K a) (k : Test K b) : Test K (fun x => a x - b x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Test.inv (h : Test K a) (nz : ∀ x ∈ K.good, a x ≠ 0) :
    Test K (fun x => (a x)⁻¹) :=
  h.apply (fun t => t⁻¹) (fun x hx => contDiffAt_id.inv (nz x hx))

theorem Test.div (h : Test K a) (k : Test K b) (nz : ∀ x ∈ K.good, b x ≠ 0) :
    Test K (fun x => a x / b x) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv nz)

theorem Test.sqrt (h : Test K a) (nz : ∀ x ∈ K.good, a x ≠ 0) :
    Test K (fun x => Real.sqrt (a x)) :=
  h.apply Real.sqrt (fun x hx => contDiffAt_id.sqrt (nz x hx))

theorem smooth_deriv {f : ℝ → ℝ} {s : ℝ} (h : ContDiffAt ℝ ∞ f s) :
    ContDiffAt ℝ ∞ (deriv f) s :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem line_coord (x d : Space A) (i : A) :
    HasDerivAt (fun t : ℝ => (x + t • d) i) (d i) 0 := by
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (d i)).const_add (x i))

theorem Test.line (h : Test K a) (hx : x ∈ K.good) (P : Vector A) :
    HasDerivAt (fun t : ℝ => a (x + t • P x)) (δ P a x) 0 := by
  apply DifferentiableAt.hasDerivAt
  induction h with
  | coord i => exact (line_coord x _ i).differentiableAt
  | const c => exact differentiableAt_const _
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | apply ha f h ih =>
    refine DifferentiableAt.comp (0 : ℝ) ?_ ih
    simpa using (h x hx).differentiableAt (by simp)
  | congr _ e ih =>
    refine ih.congr_of_eventuallyEq ?_
    filter_upwards [K.line hx (P x)] with t ht using (e _ ht).symm

theorem δ_coord (P : Vector A) (i : A) (x : Space A) :
    δ P (fun y => y i) x = P x i := (line_coord x _ i).deriv

theorem δ_const (P : Vector A) (c : ℝ) (x : Space A) :
    δ P (fun _ => c) x = 0 := (hasDerivAt_const (0 : ℝ) c).deriv

theorem δ_zero (a : Space A → ℝ) (x : Space A) :
    δ 0 a x = 0 := by simp [δ]

theorem δ_congr (P : Vector A) (hx : x ∈ K.good) (e : ∀ y ∈ K.good, a y = b y) :
    δ P a x = δ P b x := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [K.line hx (P x)] with t ht using e _ ht

theorem Test.δ_add (ha : Test K a) (hb : Test K b) (hx : x ∈ K.good) (P : Vector A) :
    δ P (fun y => a y + b y) x = δ P a x + δ P b x :=
  ((ha.line hx P).fun_add (hb.line hx P)).deriv

theorem Test.δ_sub (ha : Test K a) (hb : Test K b) (hx : x ∈ K.good) (P : Vector A) :
    δ P (fun y => a y - b y) x = δ P a x - δ P b x :=
  ((ha.line hx P).fun_sub (hb.line hx P)).deriv

theorem Test.δ_mul (ha : Test K a) (hb : Test K b) (hx : x ∈ K.good) (P : Vector A) :
    δ P (fun y => a y * b y) x = δ P a x * b x + a x * δ P b x := by
  simpa using ((ha.line hx P).fun_mul (hb.line hx P)).deriv

theorem Test.δ_apply (ha : Test K a) {f : ℝ → ℝ}
    (h : ∀ y ∈ K.good, ContDiffAt ℝ ∞ f (a y)) (hx : x ∈ K.good) (P : Vector A) :
    δ P (fun y => f (a y)) x = deriv f (a x) * δ P a x := by
  have df : HasDerivAt f (deriv f (a x)) (a (x + (0 : ℝ) • P x)) := by
    simpa using ((h _ hx).differentiableAt (by simp)).hasDerivAt
  exact (df.comp (0 : ℝ) (ha.line hx P)).deriv

theorem Test.along (ha : Test K a) (hp : Field K P) : Test K (δ P a) := by
  induction ha with
  | coord i => exact (hp i).congr (fun _ _ => (δ_coord _ _ _).symm)
  | const c => exact (Test.const 0).congr (fun _ _ => (δ_const _ _ _).symm)
  | add ha hb da db => exact (da.add db).congr (fun _ hy => (ha.δ_add hb hy P).symm)
  | mul ha hb da db =>
    exact ((da.mul hb).add (ha.mul db)).congr (fun _ hy => (ha.δ_mul hb hy P).symm)
  | apply ha f h da =>
    exact ((ha.apply (deriv f) fun _ hy => smooth_deriv (h _ hy)).mul da).congr
      (fun _ hy => (ha.δ_apply h hy P).symm)
  | congr _ e da => exact da.congr (fun _ hy => δ_congr P hy e)

/-- Coordinate-wise derivatives along a curve determine the test derivative. -/
theorem Test.curve (ha : Test K a) {g : ℝ → Space A} {t : ℝ}
    (hx : g t ∈ K.good) (hg : ∀ᶠ s in 𝓝 t, g s ∈ K.good)
    (hv : ∀ i, HasDerivAt (fun s => g s i) (P (g t) i) t) :
    HasDerivAt (fun s => a (g s)) (δ P a (g t)) t := by
  induction ha with
  | coord i => rw [δ_coord]; exact hv _
  | const c => rw [δ_const]; exact hasDerivAt_const _ _
  | add ha hb da db => rw [ha.δ_add hb hx]; exact da.fun_add db
  | mul ha hb da db => rw [ha.δ_mul hb hx]; exact da.fun_mul db
  | apply ha f h da =>
    rw [ha.δ_apply h hx]
    exact (((h _ hx).differentiableAt (by simp)).hasDerivAt.comp t da)
  | congr _ e da =>
    rw [← δ_congr P hx e]
    exact da.congr_of_eventuallyEq (hg.mono fun s h => (e _ h).symm)

/-- The change of P along Q minus the change of Q along P, in generator order. -/
def Response (K : Patch A) (P Q R : Vector A) : Prop :=
  ∀ x ∈ K.good, ∀ i, δ Q (fun y => P y i) x - δ P (fun y => Q y i) x = R x i

theorem Test.commute (ha : Test K a) (hp : Field K P) (hq : Field K Q)
    (h : Response K P Q R) (hx : x ∈ K.good) :
    δ Q (δ P a) x - δ P (δ Q a) x = δ R a x := by
  induction ha with
  | coord i =>
    simp only [show ∀ V : Vector A, δ V (fun y => y i) = fun y => V y i from
      fun V => funext (δ_coord V i)]
    exact h _ hx i
  | const c =>
    simp only [show ∀ V : Vector A, δ V (fun _ => c) = fun _ => 0 from
      fun V => funext (δ_const V c), δ_const, sub_zero]
  | add ha hb da db =>
    rw [δ_congr Q hx (fun _ hy => ha.δ_add hb hy P),
      δ_congr P hx (fun _ hy => ha.δ_add hb hy Q),
      (ha.along hp).δ_add (hb.along hp) hx, (ha.along hq).δ_add (hb.along hq) hx,
      ha.δ_add hb hx, ← da, ← db]
    ring
  | mul ha hb da db =>
    rw [δ_congr Q hx (fun _ hy => ha.δ_mul hb hy P),
      δ_congr P hx (fun _ hy => ha.δ_mul hb hy Q),
      ((ha.along hp).mul hb).δ_add (ha.mul (hb.along hp)) hx,
      ((ha.along hq).mul hb).δ_add (ha.mul (hb.along hq)) hx,
      (ha.along hp).δ_mul hb hx, (ha.along hq).δ_mul hb hx,
      ha.δ_mul (hb.along hp) hx, ha.δ_mul (hb.along hq) hx,
      ha.δ_mul hb hx, ← da, ← db]
    ring
  | @apply a ha f hf da =>
    have df : ∀ y ∈ K.good, ContDiffAt ℝ ∞ (deriv f) (a y) :=
      fun _ hy => smooth_deriv (hf _ hy)
    have dd := ha.apply (deriv f) df
    rw [δ_congr Q hx (fun _ hy => ha.δ_apply hf hy P),
      δ_congr P hx (fun _ hy => ha.δ_apply hf hy Q),
      dd.δ_mul (ha.along hp) hx, dd.δ_mul (ha.along hq) hx,
      ha.δ_apply df hx, ha.δ_apply df hx, ha.δ_apply hf hx, ← da]
    ring
  | congr _ e da =>
    rw [δ_congr Q hx (fun _ hy => (δ_congr P hy e).symm),
      δ_congr P hx (fun _ hy => (δ_congr Q hy e).symm), ← δ_congr R hx e]
    exact da

/-- Wave functionals are functions on allowed configurations. There is no
chosen expression in the definition of the operator. -/
def waves (K : Patch A) : Submodule ℂ (K.good → ℂ) where
  carrier := {p | ∃ a b, Test K a ∧ Test K b ∧ ∀ y : K.good,
    p y = ((a y : ℝ) : ℂ) + Complex.I * (b y : ℝ)}
  zero_mem' := ⟨_, _, .const 0, .const 0, by simp⟩
  add_mem' := by
    rintro p q ⟨a, b, ha, hb, ep⟩ ⟨c, d, hc, hd, eq⟩
    refine ⟨_, _, ha.add hc, hb.add hd, fun y => ?_⟩
    simp only [Pi.add_apply, ep, eq, Complex.ofReal_add]
    ring
  smul_mem' := by
    rintro z p ⟨a, b, ha, hb, ep⟩
    refine ⟨_, _, ((Test.const z.re).mul ha).sub ((Test.const z.im).mul hb),
      ((Test.const z.re).mul hb).add ((Test.const z.im).mul ha), fun y => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ep]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

abbrev Wave (K : Patch A) := ↥(waves K)

def extend (K : Patch A) (p : K.good → ℂ) (y : Space A) : ℂ := by
  classical
  exact if hy : y ∈ K.good then p ⟨y, hy⟩ else 0

theorem at_good (K : Patch A) (p : K.good → ℂ) (hx : x ∈ K.good) :
    extend K p x = p ⟨x, hx⟩ := by simp [extend, hx]

theorem wave_line (p : Wave K) (P : Vector A) (y : K.good)
    (ha : Test K a) (hb : Test K b)
    (e : ∀ z : K.good, p.val z = ((a z : ℝ) : ℂ) + Complex.I * (b z : ℝ)) :
    HasDerivAt (fun t : ℝ => extend K p.val (y.val + t • P y))
      ((δ P a y : ℂ) + Complex.I * (δ P b y : ℂ)) 0 := by
  apply ((ha.line y.property P).ofReal_comp.fun_add
    ((hb.line y.property P).ofReal_comp.const_mul Complex.I)).congr_of_eventuallyEq
  filter_upwards [K.line y.property (P y)] with t ht
  exact (at_good K p.val ht).trans (e ⟨_, ht⟩)

theorem wave_diff (p : Wave K) (P : Vector A) (y : K.good) :
    DifferentiableAt ℝ (fun t : ℝ => extend K p.val (y.val + t • P y)) 0 := by
  obtain ⟨_, _, ha, hb, e⟩ := p.property
  exact (wave_line p P y ha hb e).differentiableAt

def act (hp : Field K P) : Module.End ℂ (Wave K) where
  toFun p := ⟨fun y => deriv (fun t : ℝ => extend K p.val (y.val + t • P y)) 0, by
    obtain ⟨_, _, ha, hb, e⟩ := p.property
    exact ⟨_, _, ha.along hp, hb.along hp, fun y => (wave_line p P y ha hb e).deriv⟩⟩
  map_add' p q := by
    apply Subtype.ext
    funext y
    exact ((((wave_diff p P y).hasDerivAt.fun_add
      (wave_diff q P y).hasDerivAt).congr_of_eventuallyEq (by
        filter_upwards [K.line y.property (P y)] with t ht
        simp only [at_good K _ ht, Submodule.coe_add, Pi.add_apply])).deriv)
  map_smul' z p := by
    apply Subtype.ext
    funext y
    exact (((wave_diff p P y).hasDerivAt.const_mul z).congr_of_eventuallyEq (by
      filter_upwards [K.line y.property (P y)] with t ht
      simp only [at_good K _ ht, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul])).deriv

theorem act_at (hp : Field K P) (p : Wave K)
    (ha : Test K a) (hb : Test K b)
    (e : ∀ z : K.good, p.val z = ((a z : ℝ) : ℂ) + Complex.I * (b z : ℝ)) (y : K.good) :
    (act hp p).val y = ((δ P a y : ℂ) + Complex.I * (δ P b y : ℂ)) :=
  (wave_line p P y ha hb e).deriv

/-- First-order momentum ordering, with ℏ set to one. -/
def momentum (hp : Field K P) : Module.End ℂ (Wave K) := -Complex.I • act hp

theorem quantum (hp : Field K P) (hq : Field K Q) (hr : Field K R)
    (h : Response K P Q R) (p : Wave K) :
    momentum hp (momentum hq p) - momentum hq (momentum hp p) =
      Complex.I • momentum hr p := by
  obtain ⟨a, b, ha, hb, e⟩ := p.property
  apply Subtype.ext
  funext y
  simp only [momentum, LinearMap.smul_apply, map_smul, Submodule.coe_smul_of_tower,
    Submodule.coe_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [act_at hp _ (ha.along hq) (hb.along hq) (act_at hq p ha hb e),
      act_at hq _ (ha.along hp) (hb.along hp) (act_at hp p ha hb e),
      act_at hr p ha hb e, ← ha.commute hp hq h y.property, ← hb.commute hp hq h y.property,
      Complex.ofReal_sub, Complex.ofReal_sub]
  ring

def coordinate (K : Patch A) (i : A) : Wave K :=
  ⟨fun y => (y.val i : ℂ), _, _, .coord i, .const 0, by simp⟩

theorem momentum_coordinate (hp : Field K P) (i : A) (y : K.good) :
    (momentum hp (coordinate K i)).val y = -Complex.I * (P y i : ℂ) := by
  have e : ∀ z : K.good, (coordinate K i).val z =
      (z.val i : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by simp [coordinate]
  simp only [momentum, LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul, act_at hp _ (.coord i) (.const 0) e y, δ_coord, δ_const,
    Complex.ofReal_zero, mul_zero, add_zero]

#print axioms Test.along
#print axioms Test.curve
#print axioms Test.commute
#print axioms wave_line
#print axioms quantum
#print axioms momentum_coordinate
end JetTest
