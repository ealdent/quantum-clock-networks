import Formal.RingProduct
import Formal.RingGap
import Formal.RingIntegral

/-!
A common matrix model for all sites before grouping. At a node only
one accumulated effect changes. Affineness is tested on that coordinate.
The finite and integral averaging rules both imply the same condition.
-/
noncomputable section
namespace RingAffine
open Matrix RingGram RingProduct RingGap RingIntegral MeasureTheory
open scoped ComplexOrder MatrixOrder

abbrev States (E K : Type*) := E → Mat K
def Change {E K : Type*} (i : E) (M N : States E K) := ∀ j, j ≠ i → N j = M j
def mix {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (t : ℝ) (x y : Z) := (1-t) • x + t • y

variable {E K : Type*} {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

def Separate (F : States E K → Z) := ∀ i M N, Change i M N → ∀ t : ℝ,
  F (mix t M N) = mix t (F M) (F N)

theorem mix_const (t : ℝ) (x : Z) : mix t x x = x := by
  rw [mix,← add_smul,sub_add_cancel,one_smul]

theorem sum_mix {I : Type*} (s : Finset I) (x y : I → Z) (t : ℝ) :
    ∑ i ∈ s, mix t (x i) (y i) = mix t (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  simp only [mix,Finset.sum_add_distrib,Finset.smul_sum]

theorem product_mix {I : Type*} [DecidableEq I] (s : Finset I) (e : I ↪ E) (x y : I → K)
    {i : E} {M N : States E K} (h : Change i M N) (t : ℝ) :
    (∏ j ∈ s, mix t M N (e j) (x j) (y j)) =
    mix t (∏ j ∈ s, M (e j) (x j) (y j)) (∏ j ∈ s, N (e j) (x j) (y j)) := by
  have keep (a : Finset I) (out : ∀ j ∈ a, e j ≠ i) :
      (∏ j ∈ a, mix t M N (e j) (x j) (y j)) = (∏ j ∈ a, M (e j) (x j) (y j)) ∧
      (∏ j ∈ a, N (e j) (x j) (y j)) = ∏ j ∈ a, M (e j) (x j) (y j) := by
    constructor <;> apply Finset.prod_congr rfl <;> intro j hj
    · change mix t (M (e j)) (N (e j)) (x j) (y j) = _
      rw [h _ (out j hj),mix_const]
    · rw [h _ (out j hj)]
  by_cases hit : ∃ j ∈ s, e j = i
  · obtain ⟨k,hk,rfl⟩ := hit
    obtain ⟨u,v⟩ := keep (s.erase k) (fun _ hj => e.injective.ne (Finset.mem_erase.mp hj).1)
    rw [← Finset.mul_prod_erase _ _ hk,← Finset.mul_prod_erase s
      (fun j => M (e j) (x j) (y j)) hk,← Finset.mul_prod_erase s
      (fun j => N (e j) (x j) (y j)) hk,u,v]
    simp only [mix,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,
      add_mul,smul_mul_assoc]
  · push Not at hit
    obtain ⟨u,v⟩ := keep s hit
    rw [u,v,mix_const]

variable {I J P : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype P] [DecidableEq P]

theorem fold_mix (A B : Mat (I × J)) (t : ℝ) :
    fold (mix t A B) = mix t (fold A) (fold B) := by
  simp only [fold,mix,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem reduce_separate (e : I × J ↪ (P → K)) (g : P ↪ E) :
    Separate (fun M => reduce e (fun j => M (g j))) := by
  intro i M N h t
  have d : joint (fun j => mix t M N (g j)) =
      mix t (joint (fun j => M (g j))) (joint (fun j => N (g j))) := by
    ext x y
    exact product_mix Finset.univ g x y h t
  simp only [reduce,d]
  rw [← fold_mix]
  rfl

/-- Turn affine dependence along a coordinate into a real linear
functional and an offset. No topology is needed for this step. -/
theorem linearize (f : Z → ℝ)
    (h : ∀ x y t, f (mix t x y) = mix t (f x) (f y)) :
    ∃ L : Z →ₗ[ℝ] ℝ, ∀ x, f x = L x + f 0 := by
  let g x := f x - f 0
  have sm (t : ℝ) (x : Z) : g (t • x) = t * g x := by
    have d := h 0 x t
    simp only [mix,smul_zero,zero_add,smul_eq_mul] at d
    unfold g
    rw [d]
    ring
  have add (x y : Z) : g (x + y) = g x + g y := by
    have d := h x y (1/2)
    rw [mix,show (1:ℝ)-1/2 = 1/2 by norm_num,← smul_add] at d
    have e := sm (1/2) (x+y)
    unfold g at *
    rw [d] at e
    simp only [mix,smul_eq_mul] at e
    linarith
  exact ⟨{ toFun := g, map_add' := add, map_smul' := sm }, fun x =>
    (sub_add_cancel (f x) (f 0)).symm⟩

theorem separate_at (F : States E K → ℝ) (h : Separate F) (M : States E K) (i : E) :
    ∃ L : Mat K →ₗ[ℝ] ℝ, ∃ c, ∀ N, Change i M N → F N = L (N i) + c := by
  classical
  let f X := Function.update M i X
  have keep (X : Mat K) : Change i M (f X) := by
    intro j hj
    exact Function.update_of_ne hj _ _
  have eq (X Y : Mat K) (t : ℝ) : f (mix t X Y) = mix t (f X) (f Y) := by
    funext j
    change f _ j = mix t (f _ j) (f _ j)
    by_cases hi : j = i
    · subst j; simp only [f,Function.update_self]
    · rw [keep _ _ hi,keep _ _ hi,keep _ _ hi,mix_const]
  obtain ⟨L,e⟩ := linearize (fun X => F (f X)) (fun x y t => by
    dsimp only
    rw [eq,h i _ _ (fun j hj => (keep y j hj).trans (keep x j hj).symm)])
  refine ⟨L,F (f 0),?_⟩
  intro N w
  have same : f (N i) = N := by
    funext j
    by_cases a : j = i
    · subst j; exact Function.update_self _ _ _
    · rw [keep _ _ a,w _ a]
  exact (congrArg F same).symm.trans (e _)

variable {V : Type*} [Fintype K]

structure Process (T : History V) (H : V → States E K) : Prop where
  ok : ∀ v i, BlockOK (H v i)
  step : ∀ v, ∃ i, ∀ w, T.next v w → Change i (H v) (H w)
  weak : ∀ i (L : Mat K →ₗ[ℝ] ℝ), T.Fair (fun v => L (H v i))
  localMean : ∀ f, (∀ v, ¬T.terminal v → ∃ g, T.Fair g ∧ f v = g v ∧
    ∀ w, T.next v w → f w = g w) → T.Fair f

theorem Process.fair {T : History V} {H : V → States E K} (h : Process T H)
    (F : States E K → ℝ) (sep : Separate F) : T.Fair (fun v => F (H v)) := by
  apply h.localMean
  intro v _
  obtain ⟨i,locality⟩ := h.step v
  obtain ⟨L,d,ok⟩ := separate_at F sep (H v) i
  exact ⟨_,T.add (h.weak i L) (T.constant d),ok _ (fun _ _ => rfl),
    fun w hw => ok _ (locality w hw)⟩

theorem finite_process (D : RingStopping.Tree V) (H : V → States E K)
    (ok : ∀ v i, BlockOK (H v i))
    (site : ∀ v, ∃ i, ∀ w ∈ D.children v, Change i (H v) (H w))
    (complete : ∀ v, (D.children v).Nonempty → ∀ i, ∑ w ∈ D.children v,
      D.prob v w • H w i = H v i) : Process (finite D) H := by
  refine ⟨ok,site,?_,?_⟩
  · intro i L v hv
    dsimp only
    rw [← complete v hv i, map_sum]
    simp only [map_smul,smul_eq_mul]
  · intro f law v hv
    obtain ⟨g,fair,a,b⟩ := law v (not_not.mpr hv)
    exact (Finset.sum_congr rfl (fun w hw => congrArg (D.prob v w * ·) (b w hw))).trans
      ((fair v hv).trans a.symm)

theorem integral_process [MeasurableSpace V] (D : Branches V) (H : V → States E K)
    (ok : ∀ v i, BlockOK (H v i))
    (site : ∀ v, ∃ i, ∀ w, D.next v w → Change i (H v) (H w))
    (complete : ∀ i (L : Mat K →ₗ[ℝ] ℝ), Mean D (fun v => L (H v i))) :
    Process (history D) H := by
  refine ⟨ok,site,complete,?_⟩
  intro f law v hv
  obtain ⟨g,fair,a,b⟩ := law v (not_not.mpr hv)
  have eq : f =ᵐ[D.law v] g := (D.full v hv).mono b
  obtain ⟨int,mean⟩ := fair v hv
  exact ⟨int.congr eq.symm, (integral_congr_ae eq).trans (mean.trans a.symm)⟩

end RingAffine
