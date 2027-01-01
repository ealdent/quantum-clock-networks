import TorusCanonicalTrials
import TorusCanonicalOutcomes

/-! # Ordered records from repeated application of one physical instrument -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
open scoped Classical InnerProductSpace BigOperators
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open Pair.Sample (ev IsPOVM Positive)
open Trials (Record)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {ι : Type*} {n : ℕ} {A : ι → End} {y : ↥neutral} {z : ι → ℂ} {δ : ℝ}

/-- Apply the head of the record first. No commutation between the operators is used. -/
def W (A : ι → End) : {m : ℕ} → Record ι m → End
  | 0, _ => 1
  | m+1, x => W A (fun k : Fin m => x k.succ) * A (x 0)

/-- The one-copy effect associated to the whole record. -/
def effect (A : ι → End) (x : Record ι n) : End := star (W A x) * W A x

@[simp] theorem W_empty (A : ι → End) (x : Record ι 0) : W A x = 1 := by
  rw [W]

@[simp] theorem effect_empty (A : ι → End) (x : Record ι 0) : effect A x = 1 := by
  rw [effect,W_empty,mul_one]
  exact star_one End

/-- Separate the first observation from the record of all the later steps. -/
def prefixEquiv (ι : Type*) (n : ℕ) : ι × Record ι n ≃ Record ι (n+1) :=
  Fin.consEquiv (fun _ => ι)

theorem W_prefix (A : ι → End) (i : ι) (x : Record ι n) :
    W A (prefixEquiv ι n (i,x)) = W A x * A i := by
  change W A (Fin.cons (α:=fun _ => ι) i x) = _
  rw [W]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem effect_prefix (A : ι → End) (i : ι) (x : Record ι n) :
    effect A (prefixEquiv ι n (i,x)) = star (A i) * effect A x * A i := by
  unfold effect
  rw [W_prefix]
  erw [star_mul (W A x) (A i)]
  simp only [mul_assoc]

theorem weight_prefix (p : ι → ℝ) (i : ι) (x : Record ι n) :
    Trials.weight p (prefixEquiv ι n (i,x)) = p i * Trials.weight p x := by
  change Trials.weight p (Fin.cons (α:=fun _ => ι) i x) = _
  unfold Trials.weight
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem born (A : ι → End) (y : ↥neutral) (x : Record ι n) :
    ev y (effect A x) = ‖W A x y‖ ^ 2 := by
  rw [Pair.Sample.ev_eq,effect,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  change ((‖W A x y‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem effect_sa (A : ι → End) (x : Record ι n) : IsSelfAdjoint (effect A x) := by
  unfold IsSelfAdjoint effect
  erw [star_mul (star (W A x)) (W A x)]
  erw [star_star (W A x)]

theorem effect_pos (A : ι → End) (x : Record ι n) : Positive (effect A x) := by
  intro y
  rw [born]
  exact sq_nonneg _

theorem W_supported {B : Finset Site} (ha : ∀ i, Supported B (A i)) (x : Record ι n) :
    Supported B (W A x) := by
  induction n with
  | zero => rw [W_empty]; exact unit_supported B
  | succ n ih =>
    obtain ⟨⟨i,x⟩,rfl⟩ := (prefixEquiv ι n).surjective x
    rw [W_prefix]
    exact (ih x).mul (ha i)

theorem effect_supported {B : Finset Site} (ha : ∀ i, Supported B (A i))
    (hs : ∀ i, Supported B (star (A i))) (x : Record ι n) : Supported B (effect A x) := by
  induction n with
  | zero => rw [effect_empty]; exact unit_supported B
  | succ n ih =>
    obtain ⟨⟨i,x⟩,rfl⟩ := (prefixEquiv ι n).surjective x
    rw [effect_prefix]
    exact ((hs i).mul (ih x)).mul (ha i)

variable [Fintype ι]

theorem sum_prefix {G : Type*} [AddCommMonoid G] (f : Record ι (n+1) → G) :
    ∑ x, f x = ∑ i, ∑ x, f (prefixEquiv ι n (i,x)) := by
  rw [← (prefixEquiv ι n).sum_comp f,Fintype.sum_prod_type]

theorem total (hA : ∑ i, star (A i) * A i = 1) (n : ℕ) :
    ∑ x : Record ι n, effect A x = 1 := by
  induction n with
  | zero =>
    simp only [effect_empty,Finset.sum_const,Finset.card_univ,Record,Fintype.card_fun,
      Fintype.card_fin,pow_zero,one_smul]
  | succ n ih =>
    rw [sum_prefix]
    simp_rw [effect_prefix,← Finset.sum_mul,← Finset.mul_sum,ih,mul_one]
    exact hA

theorem isometry (hA : ∑ i, star (A i) * A i = 1) (n : ℕ) (x : ↥neutral) :
    ∑ r : Record ι n, ‖W A r x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [← born]
  rw [← map_sum,total hA,Pair.Sample.ev_one]

def index (ι : Type*) [Fintype ι] (n : ℕ) : Record ι n ≃ Fin (Fintype.card (Record ι n)) :=
  Fintype.equivFin _

theorem povm (hA : ∑ i, star (A i) * A i = 1) (n : ℕ) :
    IsPOVM (fun k => effect A ((index ι n).symm k)) :=
  ⟨fun _ => effect_sa _ _,fun _ => effect_pos _ _,
    ((index ι n).symm.sum_comp (fun x => effect A x)).trans (total hA n)⟩

#print axioms born
#print axioms effect_supported
#print axioms total
#print axioms isometry
#print axioms povm

end ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
