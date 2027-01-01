import ClockFlow.Aperture

/-! Chiral strong additivity and half-line generation are the two
external inputs about null intervals. The assembly below only needs
inclusion tests against double commutants. -/
noncomputable section
namespace ClockFlow.Lab
open Set Wedge Rays Tube
variable {A : Type*} [Monoid A] {M : ℝ → ℝ → Set A}
  {S : Set A} {a b c d x y u v l : ℝ}


def horizontal (M : ℝ → ℝ → Set A) (S : Set A) (y a c : ℝ) :=
  room M a y c y ⊆ alg S

def vertical (M : ℝ → ℝ → Set A) (S : Set A) (x b d : ℝ) :=
  room M x b x d ⊆ alg S

structure Edges (M : ℝ → ℝ → Set A) : Prop where
  joinX : ∀ S y, Join (horizontal M S y)
  joinY : ∀ S x, Join (vertical M S x)
  right : ∀ S x y, (∀ c, x < c → horizontal M S y x c) → M x (-y) ⊆ alg S
  left : ∀ S x y, (∀ d, y < d → vertical M S x y d) → (M x (-y)).centralizer ⊆ alg S

theorem SweepView.across (h : SweepView M S a b c d) (e : Edges M)
    (j : y ∈ Icc b d) (k : a < c) : horizontal M S y a c := by
  obtain ⟨r,p,z⟩ := h
  apply cover (e.joinX S y) k p
  intro x t s f g w
  have u := z (t-x) 0 (sub_nonneg.mpr f.le) le_rfl w p x ⟨s,by linarith⟩ y
    ⟨j.1,by linarith [j.2]⟩
  rwa [Sees,Edge,add_sub_cancel,add_zero] at u

theorem SweepView.up (h : SweepView M S a b c d) (e : Edges M)
    (i : x ∈ Icc a c) (k : b < d) : vertical M S x b d := by
  obtain ⟨r,p,z⟩ := h
  apply cover (e.joinY S x) k p
  intro y t s f g w
  have u := z 0 (t-y) le_rfl (sub_nonneg.mpr f.le) p w x ⟨i.1,by linarith [i.2]⟩ y
    ⟨s,by linarith⟩
  rwa [Sees,Edge,add_sub_cancel,add_zero] at u

theorem SweepView.reduce (h : SweepView M S a b c d) (g : x ≤ c) (k : y ≤ d) :
    SweepView M S a b x y := by
  obtain ⟨r,p,f⟩ := h
  refine ⟨r,p,fun u v i j m n α q β w => f u v i j m n α ⟨q.1,?_⟩ β ⟨w.1,?_⟩⟩
  · linarith [q.2]
  linarith [w.2]

theorem complete (p : M a (-b) ∩ (M a (-b)).centralizer ⊆ (univ : Set A).centralizer)
    (f : alg (M a (-b)) = M a (-b)) (e : Edges M)
    (r : ∀ x y, a < x → b < y → SweepView M S a b x y) :
    alg S = univ := by
  have l := e.right S a b (fun c h => (r c (b+1) h (by linarith)).across e
    ⟨le_rfl,by linarith⟩ h)
  have t := e.left S a b (fun d h => (r (a+1) d (by linarith) h).up e
    ⟨le_rfl,by linarith⟩ h)
  have h := centralizer_subset t
  change (alg S).centralizer ⊆ alg (M a (-b)) at h
  rw [f,alg,centralizer_centralizer_centralizer] at h
  have k := centralizer_subset l
  rw [alg,centralizer_centralizer_centralizer] at k
  apply eq_univ_of_forall
  intro z
  exact mem_centralizer_iff.mpr (fun i j =>
    (mem_centralizer_iff.mp (p ⟨h j,k j⟩) z (mem_univ z)).symm)

end ClockFlow.Lab
