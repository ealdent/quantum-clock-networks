import ModularTime.Weighted

/-! Positive mixtures cannot approximate a missing phase line by
putting mass at arbitrarily high frequencies with bounded moment. -/
namespace ModularTime.Moments
open Set Filter Topology Metric MeasureTheory
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {d : E} {G : F} {C ε M b θ : ℝ} {w : ℝ → ℝ}
  {A Q : F →L[ℝ] ℝ} {R : F →L[ℝ] E}
variable {U : E × ℝ → F} {t : E} {W : Set E}

def conclusion (U : E × ℝ → F) (G : F) (t : E) (w : ℝ → ℝ)
    (M : ℝ) (usable : ℝ → ℝ → Prop) (s : E) (C : ℝ) :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], budget w M ν →
    Integrable (fun x => U (s,x)) ν → ∀ b θ, 0 < b → b ≤ 1 → 0 ≤ θ → usable b θ →
    ‖s-t‖ ≤ C*(‖(∫ x, U (s,x) ∂ν)-G‖/b+b*θ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem misses (s : E) (h : Integrable (fun x => U (s,x)) ν)
    (v : budget w M ν) (e : 0 < ε) (c : ε*M ≤ A G/4)
    (l : ∀ x, A (U (s,x)) ≤ A G/2+ε*w x) :
    A G/4 ≤ ‖A‖ * ‖(∫ x, U (s,x) ∂ν)-G‖ := by
  have z := integral_mono (A.integrable_comp h) ((integrable_const (A G/2)).add
    (v.1.const_mul ε)) l
  simp only [Pi.add_apply] at z
  rw [A.integral_comp_comm h,integral_add (integrable_const _) (v.1.const_mul ε),
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul] at z
  apply le_trans _ (A.le_opNorm _)
  rw [map_sub,Real.norm_eq_abs]
  apply le_trans _ (neg_le_abs _)
  linarith [mul_le_mul_of_nonneg_left v.2 e.le]

omit [NormedSpace ℝ E] in
theorem guard (u : Continuous U) (size : ∀ z, ‖U z‖ ≤ 1)
    (q : Q G = 0) (n : ∀ z, 0 ≤ Q (U z)) (s : E) (a : 0 < A G)
    (lost : ∀ x, Q (U (s,x)) = 0 → A (U (s,x)) = 0)
    (mass : 0 < M) (cost : ∀ x, |x| ≤ w x) (usable : ℝ → ℝ → Prop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 s, conclusion U G t w M usable y C := by
  let ε := A G/(4*M)
  have e : 0 < ε := by unfold ε;positivity
  let K := Icc (-(‖A‖/ε)) (‖A‖/ε)
  have k : IsCompact K := isCompact_Icc
  have ca : Continuous (fun z => A (U z)) := A.continuous.comp u
  have cq : Continuous (fun z => Q (U z)) := Q.continuous.comp u
  have r : Continuous (fun x : ℝ => (s,x)) := continuous_const.prodMk continuous_id
  obtain ⟨p,j,l⟩ := Stability.ratio (p := fun x => A (U (s,x))-A G/2)
    (q := fun x => Q (U (s,x))) k ((ca.comp r).sub continuous_const) (cq.comp r)
    (fun x _ => n (s,x)) (fun x _ z => by dsimp; rw [lost x z]; linarith)
  let D := A - p • Q
  have d : D G = A G := by simp [D,q]
  have h : ∀ᶠ y in 𝓝 s, ∀ x ∈ K, D (U (y,x)) < D G/2 := by
    refine k.eventually_forall_of_forall_eventually (P := fun y x => D (U (y,x)) < D G/2) ?_
    intro x hx
    refine (D.continuous.comp u).continuousAt.eventually (gt_mem_nhds ?_)
    change D (U (s,x)) < D G/2
    rw [d]
    change A (U (s,x)) - p*Q (U (s,x)) < _
    linarith [l x hx]
  have m : 0 < D G := by rwa [d]
  let B := ‖s-t‖+1
  have b : 0 < B := by unfold B;positivity
  have near : ∀ᶠ y in 𝓝 s, ‖y-t‖ < B :=
    ((continuous_id.sub continuous_const).norm.continuousAt).eventually
      (gt_mem_nhds (show ‖s-t‖ < B by unfold B; linarith))
  refine ⟨B*((‖D‖+1)/(D G/4)),by positivity,?_⟩
  filter_upwards [h,near] with y o f
  intro ν inst v i x θ xp xu tp _
  have seen (l : ℝ) : D (U (y,l)) ≤ D G/2+ε*w l := by
    rcases le_total |l| (‖A‖/ε) with z|z
    · exact (o l (abs_le.mp z)).le.trans (le_add_of_nonneg_right
        (mul_nonneg e.le ((abs_nonneg _).trans (cost l))))
    have w' := (div_le_iff₀' e).mp (z.trans (cost l))
    have v' := (A.le_opNorm (U (y,l))).trans
      (mul_le_of_le_one_right (norm_nonneg _) (size _))
    rw [Real.norm_eq_abs] at v'
    change A (U (y,l))-p*Q (U (y,l)) ≤ _
    linarith [(le_abs_self _).trans v',mul_nonneg j.le (n (y,l))]
  have lim : ε*M ≤ D G/4 := by rw [d];unfold ε;exact le_of_eq (by field_simp)
  have bound := misses y i v e lim seen
  rw [mul_assoc,div_mul_eq_mul_div]
  refine f.le.trans (le_mul_of_one_le_right b.le ?_)
  rw [le_div_iff₀ (by positivity),one_mul]
  exact bound.trans (mul_le_mul (by linarith)
    ((le_div_self (norm_nonneg _) xp xu).trans (le_add_of_nonneg_right (mul_nonneg xp.le tp)))
    (norm_nonneg _) (by positivity))

end
end ModularTime.Moments
