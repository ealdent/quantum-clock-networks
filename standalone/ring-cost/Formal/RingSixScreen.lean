import Formal.RingSixObserve
import Formal.RingObservation

/-!
Partially substituted words. At the isolated stations one may supply
the two sensing bits of a different word. The Bell index never enters
those stations. We omit the common squared Bell normalization on these
tests, so their reference level is the number of Bell strings times the
normalized reference mass.
-/
noncomputable section
namespace RingSix
open RingGram RingProduct RingAffine RingObservation RingForest
open scoped ComplexConjugate

abbrev Stack (E I : Type) := (E → I) → (E → I) → ℂ
abbrev Datum (E I : Type) := Stack E I × ℝ
abbrev Test (E I : Type) := Datum E I →ₗ[ℝ] ℝ
abbrev PairOf (E : Type) := Finset E × Finset E

variable {E S I : Type} [Fintype E] [DecidableEq E] [Fintype S] [Fintype I]

def ordinary (w : Finset E) := w ≠ ∅ ∧ w ≠ Finset.univ
instance (w : Finset E) : Decidable (ordinary w) := by unfold ordinary; infer_instance

def plain (B : Basis E S I) (x : Finset E) : Port E I S := fun j => B (x,j)

structure Screen (B : Basis E S I) where
  iso : Finset E
  ref : Finset E
  reg : ordinary ref
  quiet : ∀ i ∈ iso, ∀ x j k, B (x,j) i = B (x,k) i

def stack (M : States E I) : Stack E I := fun x y => joint M x y
def pureData (v : Local E I ℂ) (l : ℝ) : Datum E I := (stack (rank v),l)
def energyAt : Test E I := LinearMap.snd ℝ _ _

def watt (x : Port E I S) : Test E I where
  toFun d := (∑ j, ∑ k, d.1 (x j) (x k)).re
  map_add' := by intros; simp only [Prod.fst_add,Pi.add_apply,Finset.sum_add_distrib,Complex.add_re]
  map_smul' := by
    intros
    simp only [Prod.smul_fst,Pi.smul_apply,← Finset.smul_sum,Complex.smul_re,smul_eq_mul,RingHom.id_apply]

omit [Fintype I] [DecidableEq E] in
theorem watt_pure (x : Port E I S) (v : Local E I ℂ) (l : ℝ) :
    watt x (pureData v l) = ‖ray v x‖^2 := by
  have k (a b) : stack (rank v) a b = conj (bundle v a)*bundle v b := by
    simp only [stack,joint,Matrix.of_apply,rank,pure_apply,bundle,Finset.prod_mul_distrib,map_prod]
  change (∑ j, ∑ i, stack (rank v) (x j) (x i)).re = _
  simp only [k,← Finset.mul_sum,← Finset.sum_mul,← map_sum,star_square,Complex.ofReal_re,ray]

theorem watt_gram (x : Port E I S) (G : E → Mat I) (l : ℝ) :
    watt x (stack (fun i => gram (G i)),l) =
      RingTensor.sq (answers (fun i => G i) x) := by
  have k (a b) : stack (fun i => gram (G i)) a b =
      ∑ y, conj (bundle (atGram (fun i => G i) y) a)*bundle (atGram (fun i => G i) y) b := by
    unfold stack
    rw [joint_gram,gram_apply]
    rfl
  change (∑ j, ∑ i, stack (fun i => gram (G i)) (x j) (x i)).re = _
  simp only [k]
  rw [show (∑ j, ∑ i, ∑ y, conj (bundle (atGram (fun i => G i) y) (x j))*
      bundle (atGram (fun i => G i) y) (x i)) =
    ∑ y, ∑ j, ∑ i, conj (bundle (atGram (fun i => G i) y) (x j))*
      bundle (atGram (fun i => G i) y) (x i) by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (E → I)))]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  simp only [← Finset.mul_sum,← Finset.sum_mul,← map_sum,star_square,Complex.re_sum,
    Complex.ofReal_re,RingTensor.sq,answers,ray]

def level (E I S : Type) [Fintype E] [Fintype I] [Fintype S] :=
  (Fintype.card S : ℝ) * base E I

omit [DecidableEq E] in
theorem level_pos [Nonempty I] [Nonempty S] : 0 < level E I S :=
  mul_pos (by positivity) (base_ok _ _).1

omit [DecidableEq E] in
theorem watt_ref [DecidableEq I] (x : Port E I S) (p : Function.Injective x) (l : ℝ) :
    watt x (stack (reference E I),l) = level E I S := by
  classical
  have k (j m) : stack (reference E I) (x j) (x m) = if j = m then (↑(base E I) : ℂ) else 0 := by
    by_cases z : j = m
    · subst m
      simp [stack,reference,joint,Complex.real_smul,base]
    obtain ⟨i,d⟩ := Function.ne_iff.mp (p.ne z)
    rw [if_neg z]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [reference,d])
  change (∑ j, ∑ m, stack (reference E I) (x j) (x m)).re = _
  simp [k,level]

namespace Screen
variable {B : Basis E S I} (D : Screen B)

def swap (s : PairOf E) : Port E I S := fun j i =>
  if i ∈ D.iso then B (s.2,j) i else B (s.1,j) i

def q : Test E I := watt (plain B D.ref)
def gain : Test E I := (1/2:ℝ) • (watt (plain B ∅) + watt (plain B Finset.univ)) - (3/4:ℝ) • D.q
def bill (w : Finset E) : Test E I := watt (D.swap (w,D.ref)) + watt (D.swap (D.ref,w)) - (2:ℝ) • D.q
def scatter : Test E I := ∑ w ∈ Finset.univ.filter ordinary, D.bill w

omit [Fintype S] [Fintype I] in
theorem same (x) : D.swap (x,x) = plain B x := by funext j i; simp [swap,plain]

omit [Fintype S] [Fintype I] in
theorem inject (s) : Function.Injective (D.swap s) := by
  intro j k h
  have g : B (s.1,j) = B (s.1,k) := by
    funext i
    by_cases m : i ∈ D.iso
    · exact D.quiet i m _ _ _
    simpa [swap,m] using congrFun h i
  exact congrArg Prod.snd (B.injective g)

theorem at_ref [DecidableEq I] (l : ℝ) :
    D.q (stack (reference E I),l) = level E I S ∧
    D.gain (stack (reference E I),l) = level E I S / 4 ∧
    D.scatter (stack (reference E I),l) = 0 := by
  have p (x) : Function.Injective (plain B x) := (D.same x) ▸ D.inject (x,x)
  simp only [q,gain,scatter,bill,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,watt_ref _ (p _) l,watt_ref _ (D.inject _) l]
  refine ⟨trivial,by ring,?_⟩
  exact Finset.sum_eq_zero fun _ _ => by ring

omit [Fintype I] in
theorem exchange {k : Type} [CommSemiring k] (v : Local E I k) (x y) :
    ray v (D.swap (x,y))*ray v (D.swap (y,x)) = ray v (plain B x)*ray v (plain B y) := by
  simp only [ray,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro m _
  simp only [bundle,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ D.iso
  · simp only [swap,if_pos h,plain,D.quiet i h x j m,D.quiet i h y j m]
    rw [mul_comm]
  simp only [swap,if_neg h,plain]

end Screen
end RingSix
