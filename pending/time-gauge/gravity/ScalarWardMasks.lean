import ScalarWardExchange

/-! # Separated, slightly enlarged neighborhoods of the two observations -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Commutator
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]




variable {f g : R}

theorem cutoff (hf : Apart f g) : ∃ b : R, b*f=f ∧ b*g=0 := by
  obtain ⟨u,r,t,h,ha,hb⟩ := hf
  by_cases hr : 0 ≤ r
  · exact ⟨_,Near.fixed ha hr h,Far.zero hb hr h⟩
  have hz : f = 0 := by
    apply eval_ext
    intro x
    rw [map_zero]
    exact Classical.byContradiction fun hx => hr ((abs_nonneg _).trans (ha x hx))
  exact ⟨0,by rw [hz,zero_mul],zero_mul _⟩

theorem reverse (hf : Apart f g) : Apart g f := by
  obtain ⟨b,h₁,h₀⟩ := cutoff hf
  refine ⟨b,0,1,zero_lt_one,?_,?_⟩
  · intro x hx
    have e := congrArg (eval x) h₀
    rw [map_mul,map_zero] at e
    rw [(mul_eq_zero.mp e).resolve_right hx,abs_zero]
  · intro x hx
    have e : eval x b = 1 := by
      apply mul_right_cancel₀ hx
      rw [← map_mul,h₁,one_mul]
    rw [e,abs_one]

theorem masks (hf : Apart f g) :
    ∃ a b : R,
      (∀ u, Apart f (u-a*u)) ∧ (∀ u, Apart g (u-b*u)) ∧
      (∀ u, Apart f (b*u)) ∧ (∀ u, Apart (a*u) g) ∧
      (∀ u v, Apart (a*u) (b*v)) := by
  obtain ⟨u,r,t,h,hn,hg⟩ := reverse (reverse hf)
  change Near u r f at hn
  change Far u t g at hg
  by_cases hr : 0 ≤ r
  · obtain ⟨j,hj,ht⟩ := exists_between h
    obtain ⟨i,hi,hi'⟩ := exists_between hj
    obtain ⟨k,hk,hk'⟩ := exists_between ht
    obtain ⟨l,hl,hl'⟩ := exists_between hk'
    let a := gate u i j
    let b := 1 - gate u k l
    have ha (v : R) : Near u j (a*v) := gate_near (hr.trans hi.le) hi' _ _
    have hb (v : R) : Far u k (b*v) := by
      rw [show b*v = v - gate u k l * v by unfold b; ring]
      exact gate_far (hr.trans (hj.le.trans hk.le)) hl _ _
    refine ⟨a,b,?_,?_,fun v => ⟨u,r,k,hj.trans hk,hn,hb v⟩,
      fun v => ⟨u,j,t,ht,ha v,hg⟩,fun v w => ⟨u,j,k,hk,ha v,hb w⟩⟩
    · exact fun v => ⟨u,r,i,hi,hn,gate_far (hr.trans hi.le) hi' _ _⟩
    · intro v
      rw [show v - b*v = gate u k l * v by unfold b; ring]
      exact reverse ⟨u,l,t,hl',gate_near (hr.trans (hj.le.trans hk.le)) hl _ _,hg⟩
  have hz : f=0 := by
    apply eval_ext
    intro x
    rw [map_zero]
    exact Classical.byContradiction fun hx => hr ((abs_nonneg _).trans (hn x hx))
  have zero (v : R) : Apart 0 v :=
    ⟨1,0,1,zero_lt_one,by simp,by simp⟩
  subst f
  refine ⟨0,1,fun _ => zero _,?_,fun _ => zero _,?_,?_⟩
  · intro v
    rw [one_mul,sub_self]
    exact reverse (zero _)
  · intro v
    rw [zero_mul]
    exact zero _
  · intro v w
    rw [zero_mul]
    exact zero _

#print axioms masks
end ADM.Quantum.ScalarWard.Commutator
