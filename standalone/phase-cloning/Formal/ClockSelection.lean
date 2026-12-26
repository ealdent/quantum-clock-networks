import Formal.ClockGain

/-!
Global variational result on the full product space. The energy above
the optimum bounds the expected weight of records left after erasure.
There is no projection onto well-formed configurations in the Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] [Fintype B]
variable {f : Policy G B} {D : Finset V} {q x : Word G B}

/-- Restricting a row to its component drops only zero entries. -/
theorem block_apply (a : Root f D q) (u : Word G B → ℝ) (x : Block f D q) :
    (block f D q).apply (fun t => u t.val) x = (full f D).apply u x.val := by
  apply Fintype.sum_of_injective (fun t : Block f D q => t.val) Subtype.val_injective
  · intro y n
    have h : ¬Neighbours f D x.val y := fun e => n ⟨⟨y,x.property.closed a e⟩,rfl⟩
    change (full f D).val x.val y * u y = 0
    exact mul_eq_zero_of_left (if_neg h) _
  intro t; rfl

abbrev Roots (f : Policy G B) (D : Finset V) := {q : Word G B // Root f D q}

def pieces (f : Policy G B) (D : Finset V) :
    (Σ q : Roots f D, Block f D q.val) ≃ Word G B where
  toFun t := t.2.val
  invFun x := ⟨⟨_,(origin_spec f D x).1⟩,⟨x,(origin_spec f D x).2⟩⟩
  left_inv := by
    rintro ⟨⟨q,a⟩,⟨x,p⟩⟩
    have e := origin_eq a p
    apply Sigma.ext (Subtype.ext e)
    exact Subtype.heq_iff_coe_eq (by simp [e]) |>.mpr rfl
  right_inv _ := rfl

theorem by_component (f : Policy G B) (D : Finset V) (k : Word G B → ℝ) :
    (∑ x, k x) = ∑ q : Roots f D, ∑ x : Block f D q.val, k x.val := by
  rw [← Fintype.sum_sigma (f := fun t : Σ q : Roots f D, Block f D q.val => k t.2.val)]
  exact (Fintype.sum_equiv (pieces f D) _ _ (fun _ => rfl)).symm

def bill (f : Policy G B) (D : Finset V) (x : Word G B) : ℝ :=
  price G (D ∩ active (origin f D x))

omit [Fintype B] in
theorem bill_nn (f : Policy G B) (D : Finset V) (x : Word G B) : 0 ≤ bill f D x :=
  price_nonneg _ _

theorem selection (f : Policy G B) (D : Finset V) (u : Word G B → ℝ) :
    (full f D).form u + (∑ x, bill f D x * u x ^ 2) ≤ score G D * mass u := by
  rw [Kernel.form,Kernel.pair_apply,mass,by_component f D,by_component f D (fun x => bill f D x * u x ^ 2),
    by_component f D (fun x => u x ^ 2),mul_sum,← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨q,a⟩ _
  have h := component_loss f D q (fun t => u t.val)
  rw [Kernel.form,Kernel.pair_apply,sub_mul] at h
  have c (t : Block f D q) : bill f D t.val = price G (D ∩ active q) := by
    unfold bill; rw [origin_eq a t.property]
  simp only [block_apply a u,mass] at h
  simp only [c,← mul_sum]
  exact le_sub_iff_add_le.mp h

theorem full_bound (f : Policy G B) (D : Finset V) : (full f D).Bound (score G D) := by
  intro u
  exact (le_add_of_nonneg_right (sum_nonneg fun x _ => mul_nonneg (bill_nn _ _ _) (sq_nonneg _))).trans
    (selection f D u)

def includeClean (f : Policy G B) (D : Finset V) : Clean f D ↪ Word G B :=
  ⟨Subtype.val,Subtype.val_injective⟩

def wave (f : Policy G B) (D : Finset V) : Word G B → ℝ :=
  pad (includeClean f D) (clean f D).vector

theorem wave_unit (f : Policy G B) (D : Finset V) : mass (wave f D) = 1 :=
  (mass_pad _ _).trans (clean f D).unit

theorem wave_at (x : Clean f D) : wave f D x.val = (clean f D).vector x :=
  pad_at (includeClean f D) _ _

theorem wave_on (p : Grow f D (blank G B) x) : 0 < wave f D x := by
  rw [wave_at (⟨x,p⟩ : Clean f D)]
  exact Kernel.positive _ (block_connected f D _) _

theorem wave_off (p : ¬ Grow f D (blank G B) x) : wave f D x = 0 := by
  apply pad_out
  rintro ⟨t,rfl⟩
  exact p t.property

theorem wave_optimum (f : Policy G B) (D : Finset V) :
    (full f D).form (wave f D) = score G D := by
  rw [wave,Kernel.form_pad (clean f D) _ _ (fun _ _ => rfl)]
  exact clean_radius f D

theorem wave_eigen (f : Policy G B) (D : Finset V) :
    (full f D).Eigen (score G D) (wave f D) :=
  Kernel.achieves_eigen _ (full_bound f D) (by rw [wave_optimum,wave_unit,mul_one])

theorem full_radius (f : Policy G B) (D : Finset V) : (full f D).radius = score G D := by
  apply le_antisymm (Kernel.least _ (full_bound f D))
  have h := (full f D).bound (wave f D)
  rwa [wave_optimum,wave_unit,mul_one] at h

omit [Fintype B] in
theorem bill_pos {x : Word G B} (n : ¬ Grow f univ (blank G B) x) :
    0 < bill f univ x := by
  apply price_positive
  by_contra k
  have b : origin f univ x = blank G B := by
    funext i
    by_contra h
    exact k ⟨i,mem_inter.mpr ⟨mem_univ _,mem_active.mpr h⟩⟩
  exact n (b ▸ (origin_spec f univ x).2)

theorem vanishes {u : Word G B → ℝ}
    (e : (full f univ).form u = score G univ * mass u)
    (n : ¬ Grow f univ (blank G B) x) : u x = 0 := by
  have h := selection f univ u
  rw [e] at h
  have hz : bill f univ x * u x ^ 2 ≤ ∑ t, bill f univ t * u t ^ 2 :=
    single_le_sum (f := fun t => bill f univ t * u t ^ 2)
      (fun t _ => mul_nonneg (bill_nn _ _ _) (sq_nonneg _)) (mem_univ _)
  by_contra k
  have pos := mul_pos (bill_pos n) (sq_pos_of_ne_zero k)
  linarith

theorem unique_real {u : Word G B → ℝ}
    (e : (full f univ).form u = score G univ * mass u) :
    ∃ t : ℝ, ∀ x, u x = t * wave f univ x := by
  let v := fun t : Clean f univ => u t.val
  have h : (clean f univ).Eigen (clean f univ).radius v := by
    intro x
    rw [clean_radius]
    exact (block_apply (root_blank _ _) u x).trans
      ((full f univ).achieves_eigen (full_bound f univ) e x.val)
  obtain ⟨t,k⟩ := (clean f univ).rigid (block_connected f _ _) (Kernel.eigen_achieves _ h)
  refine ⟨t,fun x => ?_⟩
  by_cases a : Grow f univ (blank G B) x
  · rw [wave_at (⟨x,a⟩ : Clean f univ)]
    exact k ⟨x,a⟩
  rw [wave_off a,vanishes e a,mul_zero]

omit [DecidableEq V] [Fintype V] [Fintype B] in
theorem Kernel.vector_equiv {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (A : Kernel X) (K : Kernel Y) (c : A.Connected)
    (e : X ≃ Y) (step : ∀ y z, A.val y z = K.val (e y) (e z)) (x : X) :
    A.vector x = K.vector (e x) := by
  let u := fun y => K.vector (e y)
  have unit : mass u = 1 :=
    (Fintype.sum_equiv e _ (fun y => (K.vector y)^2) (fun _ => rfl)).trans K.unit
  have eig : A.Eigen A.radius u := by
    intro y
    rw [A.radius_equiv K e step]
    apply Eq.trans _ (K.eigen (e y))
    apply Fintype.sum_equiv e
    intro z
    exact congrArg (· * u z) (step y z)
  obtain ⟨t,h⟩ := A.rigid c (A.eigen_achieves eig)
  have tu : u = fun y => t * A.vector y := funext h
  rw [tu,mass_scale,Kernel.unit,mul_one] at unit
  have nx : 0 ≤ u x := K.nonneg _
  rw [h x] at nx
  have a : t = 1 := by
    have nt : 0 ≤ t := nonneg_of_mul_nonneg_left nx (A.positive c x)
    nlinarith
  exact (show u x = A.vector x by rw [h,a,one_mul]).symm

theorem clean_same {C : Type} [Fintype C] {g : Policy G C}
    (e : Clean f D ≃ Clean g D)
    (step : ∀ a b, (clean f D).val a b = (clean g D).val (e a) (e b))
    (x : Clean f D) : wave f D x.val = wave g D (e x).val :=
  (wave_at x).trans ((Kernel.vector_equiv (clean f D) (clean g D)
    (block_connected f D (blank G B)) e step x).trans (wave_at (e x)).symm)

theorem policy_independent (x : Clean f D) :
    wave f D x.val = wave (fixed G) D (forget f D x).val := by
  refine clean_same (g := fixed G) (forget f D) ?_ x
  intro y z
  change (if Neighbours f D y.val z.val then (1 : ℝ) else 0) =
    if Neighbours (fixed G) D (forget f D y).val (forget f D z).val then 1 else 0
  simp only [Neighbours,forget_flip]
  split_ifs <;> rfl

end ClockNetwork
