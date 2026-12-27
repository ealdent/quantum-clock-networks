import Frontiers.time_gauge.extensions.Predictors

/-! Reverse the order of choices. A single pure common-time competitor
that matches the limiting one-copy populations incurs *twice* the minimax
error of a prediction tailored to each test. -/
namespace SizeTest
open Complex Filter Topology SizeRead
noncomputable section

variable {f y : ℝ → Triple} {b c : Triple} {E : Test} {δ : ℝ}

theorem size_from_pop (a : Triple) :
    ‖fringe a‖^2 = 4 * pop a 0 * pop a 2 * (pop a 1)^2 := by
  rw [fringe_norm]
  unfold pop
  ring

theorem size_equal (p : pop c = pop b) : ‖fringe c‖ = ‖fringe b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [size_from_pop,p,size_from_pop]

theorem opposite (c : Triple) :
    ∃ E, Allowed E ∧ ‖gain E‖ = Real.sqrt 2 / 2 ∧
      prob E c = offset E c + best c := by
  let v := rotor (-(fringe c).arg)
  obtain ⟨u,a,_⟩ := optimal (show ‖v‖ = 1 from rotor_unit _)
  refine ⟨sharpTest v,u,a,?_⟩
  rw [separate u,response,mul_assoc]
  unfold v
  rw [align,← ofReal_mul,ofReal_re]
  rfl

theorem pure_cost (o : Winding f b) (p : pop c = pop b)
    (l : ∀ E, Allowed E → Tendsto (fun s => prob E (y s)) atTop (𝓝 (prob E c))) :
    (∀ E, Allowed E → late (fun s => prob E (f s)) (fun s => prob E (y s)) δ)
      ↔ 2 * best b ≤ δ := by
  have sc : best c = best b := by rw [best,best,size_equal p]
  constructor
  · intro tests
    obtain ⟨E,h,a,m⟩ := opposite c
    have v := (exact_error o h (l E h)).mp (tests E h)
    rw [m,same_offset p,sc,sub_add_cancel_left,abs_neg,abs_of_nonneg
      (by unfold best;positivity),swingSize,a] at v
    rw [two_mul]
    exact v
  intro bound E h
  rw [exact_error o h (l E h),separate h,same_offset p,sub_add_cancel_left,abs_neg]
  have d : |(gain E * fringe c).re| ≤ best b :=
    (abs_re_le_norm _).trans ((norm_mul _ _).trans_le
      (((largest c).1 E h).trans_eq sc))
  exact (add_le_add ((largest b).1 E h) d).trans (by rwa [← two_mul])

theorem one_model (o : Winding f b) (fit : fits y)
    (ok : ∀ i, Tendsto (fun s => pop (y s) i) atTop (𝓝 (pop b i))) :
    (∀ E, Allowed E → late (fun s => prob E (f s)) (fun s => prob E (y s)) δ)
      ↔ 2 * best b ≤ δ := by
  obtain ⟨w,T,c,n,l⟩ := fit
  have pc := pop_limit n l
  have e (s : ℝ) : bend (linearPhase (T s)) = 0 := by norm_num [bend,linearPhase]
  have t := rotated n l
  simp only [e,rotor,ofReal_zero,mul_zero,exp_zero,one_mul] at t
  refine pure_cost o (show pop c = pop b from funext fun i =>
    tendsto_nhds_unique (pc i) (ok i)) ?_
  intro E h
  simp_rw [separate h]
  exact (steadies E pc).add ((continuous_re.tendsto _).comp (t.const_mul (gain E)))

theorem any_phase (o : Winding f b) (θ : ℝ) (T : ℝ → ℝ) :
    (∀ E, Allowed E → late (fun s => prob E (f s))
      (fun s => prob E (clock T (tune θ b) s)) δ) ↔ 2 * best b ≤ δ := by
  refine one_model o (model T (tuned_ne _ o.nz)) ?_
  intro i
  simp_rw [clock,pop_turn,(tuned _ _).1]
  exact tendsto_const_nhds

theorem two_copies {k q e : ℝ} {u : Triple}
    (hk : 0 < k) (he : 0 < e) (nz : ∀ i, u i ≠ 0) (g : growing k q e u f) :
    (∃ d, Tendsto (fun s => prob (sharpTest 1) (f s)) atTop (𝓝 d)) ↔ fits f := by
  have a := feasible (norm_one (α:=ℂ))
  constructor
  · rintro ⟨d,l⟩
    by_contra bad
    obtain ⟨lo,hi⟩ := (visible_iff hk he nz g).mp bad
    have ok := winding hk he hi (nz 0) g
    have v := (exact_error ok a l (δ:=0)).mp (by
      intro ε hε
      exact .of_forall fun _ => by simp [hε])
    rw [(largest _).2.2.1] at v
    have b : 0 < best (remaining k q e u) :=
      mul_pos (by positivity) (positive hk he lo nz)
    exact (not_lt.mpr v) (add_pos_of_pos_of_nonneg b (abs_nonneg _))
  · intro fit
    obtain ⟨c,_,p⟩ := stable a fit
    exact ⟨_,p⟩

end
end SizeTest
