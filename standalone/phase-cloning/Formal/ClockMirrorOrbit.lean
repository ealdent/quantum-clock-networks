import Formal.ClockMirrorMeter

/-!
Conjugate transitions which rotate at the same frequency have
only two compatible phases. All populations of energy eigenmodes
are constant on every orbit, including those of the two windings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate

theorem binary_phase {z w r : ℂ} (p : r * conj r = 1)
    (h : w = r*z) (k : conj w = r*conj z) : w = z ∨ w = -z := by
  by_cases a : z = 0
  · left; rw [h,a,mul_zero]
  have hk : conj z ≠ 0 := by
    intro q
    apply a
    rw [← starRingEnd_self_apply z,q,map_zero]
  rw [h,map_mul] at k
  have eq := mul_right_cancel₀ hk k
  rw [eq] at p
  have d : (r-1)*(r+1) = 0 := by linear_combination p
  rcases mul_eq_zero.mp d with u|u
  · left; rw [h,sub_eq_zero.mp u,one_mul]
  right; rw [h,eq_neg_of_add_eq_zero_left u,neg_one_mul]

theorem rotation_unit (r s : ℝ) : rotation r s * conj (rotation r s) = 1 := by
  rw [rotation,← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,add_neg_cancel,Complex.exp_zero]

theorem population (g : Wave n q) (r : ℝ) (k : H g = (r:ℂ) • g)
    (D : ℝ → Twin (Basis n q)) (h : Solves D) (s : ℝ) :
    element g g (D s) = element g g (D 0) := by
  rw [same_rate g g D h r r k k,sub_self]
  simp [rotation]

variable (e : (n:ZMod q) ≠ 0)

theorem identify (a d z : ℂ) :
    let S := mirror (rest n q) (windings e) a d z
    element (rest n q) (rest n q) S = 2*a ∧
    element (travel false n q) (travel false n q) S = d ∧
    component false S = z ∧ component true S = conj z :=
  extract _ _ _ _ _ (stationary e).2 (orthogonal false e) (orthogonal true e)

theorem two_phases (D : ℝ → Twin (Basis n q)) (h : Solves D) (s : ℝ)
    (a d z b f w : ℂ)
    (u : D 0 = mirror (rest n q) (windings e) a d z)
    (v : D s = mirror (rest n q) (windings e) b f w) :
    b = a ∧ f = d ∧ (w = z ∨ w = -z) := by
  have x := identify e a d z
  have y := identify e b f w
  have k := population (rest n q) 1 (by
    rw [Complex.ofReal_one,one_smul]; exact (stationary e).1) D h s
  have p := population (travel false n q) (1+spacing n)
    (by rw [Complex.ofReal_add,Complex.ofReal_one]; exact (traveling false e).1) D h s
  rw [u,v,x.1,y.1] at k
  rw [u,v,x.2.1,y.2.1] at p
  refine ⟨mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) k,p,
    binary_phase (rotation_unit (spacing n) s) ?_ ?_⟩
  · have g : component false (D s) = rotation (spacing n) s * component false (D 0) :=
      evolution_test false e D h s
    rwa [u,v,x.2.2.1,y.2.2.1] at g
  have g : component true (D s) = rotation (spacing n) s * component true (D 0) :=
    evolution_test true e D h s
  rwa [u,v,x.2.2.2,y.2.2.2] at g

include e in
theorem at_most_two (P : Meter n (Basis n q)) (r : P.RealEffects) (c : ZMod n → ℝ)
    (h : Follows (symmetricRead P c)) :
    ∃ A B : Twin (Basis n q), ∀ t, symmetricRead P c t = A ∨ symmetricRead P c t = B := by
  obtain ⟨D,d,u,v⟩ := h
  obtain ⟨a,f,z,k⟩ := mirror_image P e 0 r c
  refine ⟨mirror (rest n q) (windings e) a f z,mirror (rest n q) (windings e) a f (-z),?_⟩
  intro t
  obtain ⟨b,g,w,m⟩ := mirror_image P e t r c
  obtain ⟨s,j⟩ := v t
  obtain ⟨rfl,rfl,q⟩ := two_phases e D d s _ _ _ _ _ _ (u.trans k) (j.trans m)
  rcases q with rfl|rfl
  · exact Or.inl m
  exact Or.inr m

end ClockNetwork.Resonance
