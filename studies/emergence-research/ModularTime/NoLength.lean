import ModularTime.NoSweep

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private lemma fit {a b c l X K C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (hk : 0 ≤ K) (hp : 0 ≤ X) (e : a^2 = b^2+c^2) (g : l ≤ X*b) (h : a ≤ K*l)
    (v : 2*K*X^2 ≤ C) : l ≤ C*(a-c) := by
  have q : c ≤ a := by nlinarith
  rcases hb.eq_or_lt with p|p
  · rw [← p,mul_zero] at g
    exact g.trans (mul_nonneg (le_trans (by positivity) v) (sub_nonneg.mpr q))
  have A := mul_le_mul_of_nonneg_left g hk
  have B : b^2 ≤ 2*(K*X*b)*(a-c) := by
    nlinarith only [e,mul_le_mul_of_nonneg_right
      (show a+c ≤ 2*(K*X*b) by linarith) (sub_nonneg.mpr q)]
  refine g.trans (le_trans ?_ (mul_le_mul_of_nonneg_right v (sub_nonneg.mpr q)))
  apply le_of_mul_le_mul_right _ p
  linarith only [mul_le_mul_of_nonneg_left B hp]

private theorem byLength {M : List ι → Prop} (l : List ι)
    (ind : ∀ r, (∀ q : List ι, q.length < r.length → M q) → M r) : M l := by
  induction a : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    exact ind l (fun q hq => ih q.length (by omega) q rfl)

theorem onSet {u : ι → H} (hu : Unit u) (s : Finset ι) :
    ∃ C : ℝ, 0 ≤ C ∧ Uniform u s C := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      refine ⟨0,le_rfl,?_⟩
      intro l m x
      cases l with
      | nil => simp [variation]
      | cons i l => exact False.elim (Finset.notMem_empty _ (m i (by simp)))
    obtain ⟨X,n,bound⟩ := properBound h ih
    obtain ⟨K,p,full⟩ := seen hu h
    let C := X+2*K*(X+1)^2
    have c : 0 ≤ C := by unfold C; positivity
    refine ⟨C,c,?_⟩
    intro l
    induction l using byLength with
    | ind l prev =>
      intro m x
      by_cases a : ∀ i ∈ s, i ∈ l
      · obtain ⟨q,i,r,rfl,skip,active⟩ := sweep h a
        have pr : ∀ j ∈ r, j ∈ s := fun j h => m j (by simp [h])
        have pq : ∀ j ∈ q, j ∈ s := fun j h => m j (by simp [h])
        have s1 := bound q pq skip x
        have s2 : variation u (q++[i]) x ≤ (X+1)*loss u (q++[i]) x := by
          have t := total hu q [i] x
          rw [lossSq hu [i],path,path] at t
          have t1 := split (hu i) (path u q x)
          have t2 := lossPos u (q++[i]) x
          have t3 : loss u q x ≤ loss u (q++[i]) x :=
            le_of_sq_le_sq (by linarith [sq_nonneg ‖⟪u i,path u q x⟫_ℂ‖]) t2
          have t4 : ‖⟪u i,path u q x⟫_ℂ‖ ≤ loss u (q++[i]) x :=
            le_of_sq_le_sq (by linarith [sq_nonneg (loss u q x)]) t2
          rw [splitVariation,variation,variation]
          linarith [mul_le_mul_of_nonneg_left t3 n]
        have f := fit (lossPos _ _ _) (lossPos _ _ _) (lossPos _ _ _) p (by linarith)
          (total hu (q++[i]) r x) s2 (full _ _ active m x)
          (show 2*K*(X+1)^2 ≤ C by unfold C; linarith)
        rw [splitVariation]
        have a1 := prev r (by simp; omega) pr (path u (q++[i]) x)
        linarith
      · exact (bound l m a x).trans (mul_le_mul_of_nonneg_right
          (show X ≤ C by unfold C; exact le_add_of_nonneg_right (by positivity)) (lossPos _ _ _))

theorem bounded [Finite ι] {u : ι → H} (h : Unit u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l x, variation u l x ≤ C*‖x‖ := by
  letI := Fintype.ofFinite ι
  obtain ⟨C,p,q⟩ := onSet h Finset.univ
  refine ⟨C,p,fun l x => (q l (fun _ _ => Finset.mem_univ _) x).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ p
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [lossSq h]
  exact sub_le_self _ (sq_nonneg _)

end ModularTime.Depth

