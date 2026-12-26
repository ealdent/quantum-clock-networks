import Formal.RingBell

/-!
One laboratory changes at a time. The probability of each physical input
is affine in the changing blocks, including for an adaptive choice of site.
This justifies the interpolation used in the threshold argument.
-/
noncomputable section
namespace RingLocal
open Matrix RingRows RingTensor RingGram RingBell RingCrossing
open scoped ComplexOrder MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J]

theorem add_left (M N X : Mat I) : bell (M + N) X = bell M X + bell N X := by
  simp only [bell, add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re, add_div]

theorem add_right (M N X : Mat I) : bell X (M + N) = bell X M + bell X N := by
  simp only [bell, add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re, add_div]

theorem smul_left (t : ℝ) (M X : Mat I) : bell (t • M) X = t * bell M X := by
  simp only [bell, smul_apply, smul_mul_assoc, ← Finset.smul_sum]
  rw [Complex.real_smul, Complex.re_ofReal_mul, mul_div_assoc]

theorem smul_right (t : ℝ) (M X : Mat I) : bell X (t • M) = t * bell X M := by
  simp only [bell, smul_apply, mul_smul_comm, ← Finset.smul_sum]
  rw [Complex.real_smul, Complex.re_ofReal_mul, mul_div_assoc]

omit [Fintype I] [Fintype J] in
theorem tensor_add_left (M N : Mat I) (X : Mat J) :
    tensor (M + N) X = tensor M X + tensor N X := by
  ext
  simp [tensor,add_mul]

omit [Fintype I] [Fintype J] in
theorem tensor_add_right (M N : Mat I) (X : Mat J) :
    tensor X (M + N) = tensor X M + tensor X N := by
  ext
  simp [tensor,mul_add]

omit [Fintype I] [Fintype J] in
theorem tensor_smul_left (t : ℝ) (M : Mat I) (X : Mat J) :
    tensor (t • M) X = t • tensor M X := by
  ext
  simp only [tensor,of_apply,smul_apply,smul_mul_assoc]

omit [Fintype I] [Fintype J] in
theorem tensor_smul_right (t : ℝ) (M : Mat I) (X : Mat J) :
    tensor X (t • M) = t • tensor X M := by
  ext
  simp only [tensor,of_apply,smul_apply,mul_smul_comm]

theorem block_mix {M N : Mat I} (a : BlockOK M) (b : BlockOK N)
    {t : ℝ} (t₀ : 0 ≤ t) (t₁ : t ≤ 1) : BlockOK ((1-t) • M + t • N) := by
  refine ⟨(a.positive.smul (sub_nonneg.mpr t₁)).add (b.positive.smul t₀),?_⟩
  rw [trace_add, trace_smul, trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact (mix_le a.bound b.bound t₀ t₁).trans_eq (mix_const t 1)

theorem unit_mix {x y t : ℝ} (a : 0 ≤ x ∧ x ≤ 1) (b : 0 ≤ y ∧ y ≤ 1)
    (t₀ : 0 ≤ t) (t₁ : t ≤ 1) : 0 ≤ mix t x y ∧ mix t x y ≤ 1 :=
  ⟨(mix_const t 0).symm.trans_le (mix_le a.1 b.1 t₀ t₁),
    (mix_le a.2 b.2 t₀ t₁).trans_eq (mix_const t 1)⟩

theorem valid_mix {s u : Data} (v : Valid s) (w : Valid u)
    {t : ℝ} (t₀ : 0 ≤ t) (t₁ : t ≤ 1) : Valid ((1-t) • s + t • u) :=
  ⟨fun x => block_mix (v.a x) (w.a x) t₀ t₁, fun x => block_mix (v.c x) (w.c x) t₀ t₁,
    fun x => block_mix (v.b x) (w.b x) t₀ t₁, fun i j => unit_mix (v.p i j) (w.p i j) t₀ t₁,
    fun i j => unit_mix (v.q i j) (w.q i j) t₀ t₁⟩

inductive Site where | endA | endC | hubB | satP | satQ
  deriving DecidableEq

/-- Replace the named component of s by the corresponding component of u. -/
def edit (site : Site) (s u : Data) : Data :=
  match site with
  | .endA => (A u,C s,B s,P s,Q s)
  | .endC => (A s,C u,B s,P s,Q s)
  | .hubB => (A s,C s,B u,P s,Q s)
  | .satP => (A s,C s,B s,P u,Q s)
  | .satQ => (A s,C s,B s,P s,Q u)

theorem self_edit (p : Site) (s : Data) : edit p s s = s := by cases p <;> rfl

def Local (s u : Data) := ∃ p, edit p s u = u

theorem linear_witness (g : Data → ℝ) (a : ∀ x y, g (x + y) = g x + g y)
    (b : ∀ (t : ℝ) x, g (t • x) = t * g x) :
    ∃ L : Data →ₗ[ℝ] ℝ, ∃ d : ℝ, ∀ u, g u = L u + d := by
  let L : Data →ₗ[ℝ] ℝ := { toFun := g, map_add' := a, map_smul' := b }
  exact ⟨L,0,fun u => (add_zero _).symm⟩

theorem affine (m : Mode) (p : Site) (s : Data) (z w : Cell) :
    ∃ L : Data →ₗ[ℝ] ℝ, ∃ d : ℝ, ∀ u, born m (edit p s u) z w = L u + d := by
  by_cases unused : m = .single ∧ p = .hubB
  · obtain ⟨rfl,rfl⟩ := unused
    refine ⟨0, born .single s z w, ?_⟩
    intro u
    rw [LinearMap.zero_apply,zero_add]
    rfl
  apply linear_witness
  · intro x y
    cases m <;> cases p <;> first
      | exact False.elim (unused ⟨rfl,rfl⟩)
      | simp only [born, tests, hub, edit, A, B, C, P, Q, Prod.fst_add, Prod.snd_add,
          Pi.add_apply, tensor_add_left, tensor_add_right, add_left, add_right, mul_add, add_mul]
  · intro t x
    cases m <;> cases p <;> first
      | exact False.elim (unused ⟨rfl,rfl⟩)
      | simp only [born, tests, hub, edit, A, B, C, P, Q, Prod.smul_fst, Prod.smul_snd,
          Pi.smul_apply, tensor_smul_left, tensor_smul_right, smul_left, smul_right, smul_eq_mul]
        ring

theorem edit_mix (p : Site) (s u : Data) (t : ℝ) :
    edit p s ((1-t) • s + t • u) = (1-t) • s + t • edit p s u := by
  have e {X : Type} [AddCommGroup X] [Module ℝ X] (x : X) :
      (1-t) • x + t • x = x := by rw [← add_smul, sub_add_cancel, one_smul]
  cases p <;> simp only [Prod.ext_iff,edit,A,B,C,P,Q,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,e,and_self]

theorem interpolate_born {s u : Data} (locality : Local s u) (m : Mode) (t : ℝ) :
    born m ((1-t) • s + t • u) = blend t (born m s) (born m u) := by
  obtain ⟨p,h⟩ := locality
  funext z w
  obtain ⟨L,d,f⟩ := affine m p s z w
  have eq := f ((1-t) • s + t • u)
  rw [edit_mix,h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
  have es := f s
  have eu := f u
  rw [self_edit] at es
  rw [h] at eu
  unfold blend mix
  rw [eq,es,eu]
  ring

theorem local_step {s u : Data} (v : Valid s) (w : Valid u) (locality : Local s u)
    (m : Mode) : LocalStep m (born m s) (born m u) := by
  intro t t₀ t₁
  rw [← interpolate_born locality]
  exact physical (valid_mix v w t₀ t₁) m

end RingLocal
