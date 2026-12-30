import ModularTime.CliffTones

noncomputable section
namespace ModularTime.Clifford.Cosine
open Real Set Submodule
open scoped InnerProductSpace
variable {K : Type*} [Fintype K]
variable {ω a : K → ℝ}

abbrev hull (ω a : K → ℝ) := span ℝ (range (vec ω a))

theorem stable (t : ℝ) {x : Space K} (b : x ∈ hull ω a) :
    flow ω t x ∈ hull ω a := by
  induction b using Submodule.span_induction with
  | mem v h =>
    obtain ⟨i,rfl⟩ := h
    rw [shifted]
    exact subset_span (mem_range_self _)
  | zero => simp
  | add _ _ _ _ u v => rw [map_add];exact add_mem u v
  | smul r _ _ u => rw [map_smul];exact smul_mem _ _ u

theorem clean (ω : K → ℝ) (t : ℝ) (j : K) (x : Space K) (k : K) (b : Bool) :
    (flow ω t x + flow ω (-t) x - (2*cos (ω j*t)) • x) (k,b) =
        2*(cos (ω k*t) - cos (ω j*t))*x (k,b) := by
  cases b <;> simp [flow] <;> ring

theorem distinct {x y : ℝ} (h : 0<x) (z : 0<y) (m : x≠y) :
    ∃ t, cos (x*t) ≠ cos (y*t) := by
  let t := π/(x+y)
  have p : 0<t := by unfold t; positivity
  have d : x*t+y*t=π := by
    rw [← add_mul]
    unfold t
    field_simp
  have u := mul_pos h p
  have v := mul_pos z p
  exact ⟨t,fun b => m (mul_right_cancel₀ p.ne' (strictAntiOn_cos.injOn
    ⟨u.le,by linarith⟩ ⟨v.le,by linarith⟩ b))⟩

theorem remove (f : Function.Injective ω) (p : ∀ k, 0<ω k) (q : ∀ k, a k≠0)
    (k : K) (S : Finset K) (b : k ∉ S) : ∃ x ∈ hull ω a,
    x (k,true) ≠ 0 ∧ (∀ j, x (j,false)=0) ∧ (∀ j ∈ S, x (j,true)=0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨vec ω a (0,true),subset_span (mem_range_self _),by simp [vec,sign,q],
      by simp [vec],by simp⟩
  | @insert j S hj ih =>
    rw [Finset.mem_insert,not_or] at b
    obtain ⟨t,w⟩ := distinct (p k) (p j) (f.ne b.1)
    obtain ⟨x,m,l,u,v⟩ := ih b.2
    refine ⟨_,sub_mem (add_mem (stable t m) (stable (-t) m))
      ((hull ω a).smul_mem (2*cos (ω j*t)) m),?_,?_,?_⟩
    · rw [clean]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr w)) l
    · intro i;rw [clean,u,mul_zero]
    · intro i h
      rw [clean]
      rcases Finset.mem_insert.mp h with rfl|z
      · rw [sub_self,mul_zero,zero_mul]
      · rw [v _ z,mul_zero]

variable [DecidableEq K]

theorem cosine (f : Function.Injective ω) (p : ∀ k, 0<ω k) (q : ∀ k, a k≠0)
    (k : K) : axis true k ∈ hull ω a := by
  obtain ⟨x,m,l,u,v⟩ := remove f p q k (Finset.univ.erase k) (Finset.notMem_erase _ _)
  have y : axis true k=(x (k,true))⁻¹ • x := by
    apply PiLp.ext
    rintro ⟨i,_|_⟩
    · simp [axis,EuclideanSpace.single_apply,u]
    by_cases z : i=k
    · subst i; simp [axis,EuclideanSpace.single_apply,l]
    have z' := v i (Finset.mem_erase.mpr ⟨z,Finset.mem_univ _⟩)
    simp [axis,EuclideanSpace.single_apply,z,z']
  rw [y];exact smul_mem _ _ m

theorem sine (f : Function.Injective ω) (p : ∀ k, 0<ω k) (q : ∀ k, a k≠0)
    (k : K) : axis false k ∈ hull ω a := by
  have h := stable ((π/2)/ω k) (cosine f p q k)
  rw [(plane ω k).rotate,mul_div_cancel₀ _ (p k).ne',cos_pi_div_two,sin_pi_div_two,
    zero_smul,one_smul,zero_add] at h
  exact h

end ModularTime.Clifford.Cosine

