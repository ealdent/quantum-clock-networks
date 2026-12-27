import Formal.ClockInterveneRegion

/-! Sharp rates for an unknown shared contact, including the case of
a detector with a fair pooled output. A single two-mode contact suffices
at either optimum. -/
noncomputable section
namespace ClockNetwork.Intervene
open scoped ComplexConjugate
open Complex

/-- An arbitrary pair of physical output rates admits a realization with
the least possible occupation drift. -/
theorem attain_drift (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∃ (T : Contact Bool Bool) (x : Ket Bool), Normal x ∧
      prob (T.run x) = p ∧ prob (T.run (mark x)) = q ∧
      |prob x - p| = minimumDrift p q := by
  have ha : 0 ≤ affinity p q := by unfold affinity; positivity
  suffices ∃ r, Compatible r p q ∧ |r-p| = minimumDrift p q by
    obtain ⟨r,h,e⟩ := this
    obtain ⟨T,x,hx,hr,he,ho,_⟩ := implement h
    exact ⟨T,x,hx,he,ho,hr.symm ▸ e⟩
  unfold minimumDrift
  rcases le_or_gt |1-2*p| (affinity p q) with h|h
  · exact ⟨p,⟨hp,hp',hp,hp',hq,hq',h⟩,by rw [max_eq_left (by linarith)]; simp⟩
  rw [max_eq_right (by linarith)]
  by_cases hl : 0 ≤ 1-2*p
  · rw [abs_of_nonneg hl] at h ⊢
    refine ⟨(1-affinity p q)/2,⟨by linarith,by linarith,hp,hp',hq,hq',?_⟩,?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_neg (lt_of_not_ge hl)] at h ⊢
    refine ⟨(1+affinity p q)/2,⟨by linarith,by linarith,hp,hp',hq,hq',?_⟩,?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_of_neg (by linarith)]; ring

def pair (p : ℝ) : Ket Unit := fun b _ => root p b

theorem pair_prob {p : ℝ} (hp : 0 ≤ p) : prob (pair p) = p := by
  simp [prob, mass, pair, root, Real.mul_self_sqrt hp]

theorem pair_normal {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) : Normal (pair p) := by
  rw [Normal, pair_prob hp]
  simp [pair, mass, root, Real.mul_self_sqrt (sub_nonneg.mpr hu)]

/-- Reflection about the input ray, not about its orthogonal complement. -/
def diffuser {D : Type*} [Fintype D] (x : Ket D) : Contact D D where
  run v := -(mirror x).run v
  iso v w := by
    rw [← (mirror x).neg, ← (mirror x).neg, (mirror x).iso]
    simp [ip, innerPart]
  neg v := by rw [(mirror x).neg]

theorem fixed {D : Type*} [Fintype D] {x : Ket D} (hx : Normal x) :
    (diffuser x).run x = x := by
  change -(reflect x x) = x
  rw [reflect, (normal_iff x).mp hx, div_one, mul_one, two_smul]
  simp

theorem amplified {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    prob ((diffuser (pair p)).run (mark (pair p))) = p*(3-4*p)^2 := by
  have h := pair_normal hp hu
  have a : (diffuser (pair p)).run (mark (pair p)) true () =
      (((3-4*p)*√p : ℝ) : ℂ) := by
    change -(reflect (pair p) (mark (pair p)) true ()) = _
    rw [reflect, overlap h, pair_prob hp, (normal_iff _).mp h]
    simp [pair, mark, commands, root]
    ring
  rw [prob, mass, Fintype.sum_unique]
  change normSq ((diffuser (pair p)).run (mark (pair p)) true ()) = _
  rw [a, Complex.normSq_ofReal, mul_mul_mul_comm, Real.mul_self_sqrt hp]
  ring

theorem stationary_attains :
    ∃ (T : Contact Unit Unit) (x : Ket Unit), Normal x ∧ T.run x = x ∧ win T x = ceiling := by
  let p := (1-√3/3)/2
  have hp : 0 ≤ p := by unfold p; nlinarith [sqrt_three]
  have hu : p ≤ 1 := by unfold p; linarith [Real.sqrt_nonneg (3:ℝ)]
  have h := pair_normal hp hu
  refine ⟨diffuser (pair p), pair p, h, fixed h, ?_⟩
  rw [fair_coins, fixed h, pair_prob hp, amplified hp hu, score, ceiling, limit]
  unfold p
  linarith only [congrArg (fun u : ℝ => u*√3) sqrt_three]

theorem balanced_attains :
    ∃ (T : Contact Unit Unit) (x : Ket Unit), Normal x ∧ T.run x = x ∧
      prob (T.run x) + prob (T.run (mark x)) = 1 ∧ win T x = (1+√2/2)/2 := by
  let p := (1-√2/2)/2
  have s : (√2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ p := by unfold p; nlinarith
  have hu : p ≤ 1 := by unfold p; linarith [Real.sqrt_nonneg (2:ℝ)]
  have h := pair_normal hp hu
  refine ⟨diffuser (pair p), pair p, h, fixed h, ?_⟩
  rw [fair_coins, fixed h, pair_prob hp, amplified hp hu, score]
  unfold p
  constructor <;> linarith only [s, congrArg (fun u : ℝ => u*√2) s]

end ClockNetwork.Intervene
