import ModularTime.NoMixture

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {u : ι → H} {v : ι → G} {J : H →ₗ[ℂ] G} {W : H →ₗᵢ[ℂ] G}
  {K κ : ℝ} {x : H} {y : G}

/-- A randomized binary decision after at most N first-yes segments.
    Each start may be any allowed pair, even if the previous yes did not
    produce that state. This relaxation also permits resets. Redundant
    deterministic yes questions are deleted. -/
inductive Decides (u : ι → H) (v : ι → G) (ready : H → G → Prop) (L : ℕ) (c : ℝ) :
    ℕ → ℝ → ℝ → Prop
  | stop {N : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) : Decides u v ready L c N a a
  | run {N : ℕ} {x : H} {y : G} {l : List ι}
      (init : ready x y) (limit : l.length ≤ L)
      (start : l = [] ∨ ∃ i r, l = i::r ∧ c ≤ ‖no (u i) x‖)
      {a b : Fin (l.length+1) → ℝ}
      (next : ∀ i, Decides u v ready L c N (a i) (b i)) :
      Decides u v ready L c (N+1) (pass (roots u l x) a) (pass (roots v l y) b)

def ready (J : H →ₗ[ℂ] G) (W : H →ₗᵢ[ℂ] G) (κ : ℝ) (x : H) (y : G) :=
  Start J W κ x y ∧ ‖y‖ = 1

variable {N L : ℕ} {c a b : ℝ}

theorem tail (p : Unit u) (q : ∀ i j, 1/2 ≤ ‖⟪u i,u j⟫_ℂ‖) (c1 : c ≤ 1)
    (sx : ‖x‖ = 1) {l : List ι} (w : l = [] ∨ ∃ i r, l = i::r ∧ c ≤ ‖no (u i) x‖) :
    c ≤ (2:ℝ)^l.length * ‖path u l x‖ := by
  rcases w with e|⟨i,r,e,f⟩
  · simp only [e,path,List.length_nil,pow_zero,one_mul,sx,c1]
  subst l
  have z := survives p q (zero (p i) x) r
  rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ)<2^r.length)] at z
  rw [List.length_cons,path,pow_succ]
  linarith [mul_nonneg (show 0 ≤ (2:ℝ)^r.length by positivity) (norm_nonneg (path u r (no (u i) x)))]

theorem history (p : Comparison u v J W K κ) (q : ∀ i j, 1/2 ≤ ‖⟪u i,u j⟫_ℂ‖)
    (c0 : 0 < c) (c1 : c ≤ 1) (h : Decides u v (ready J W κ) L c N a b) :
    a ∈ Set.Icc (0:ℝ) 1 ∧ b ∈ Set.Icc (0:ℝ) 1 ∧ gap a b ≤ N*pay K κ c L := by
  induction h with
  | @stop n a r =>
    refine ⟨r,r,?_⟩
    rw [gap,← sq, ← sq (√(1-a)),Real.sq_sqrt r.1,Real.sq_sqrt (sub_nonneg.mpr r.2)]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pay_pos K κ c L)]
  | @run n x y l init limit start a b _ ih =>
    have m : (∑ j, roots u l x j ^ 2) = 1 := by rw [mass p.ideal, init.1.one,one_pow]
    have r : (∑ j, roots v l y j ^ 2) = 1 := by rw [mass p.other, init.2,one_pow]
    have f := fun i => (ih i).1
    have g := fun i => (ih i).2.1
    refine ⟨valid _ m f,valid _ r g,?_⟩
    have E := cost p init.1 l limit c0 (tail p.ideal q c1 init.1.one start)
    have D := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pay_pos K κ c L)
    refine (join _ _ _ _ (positive _ _ _) (positive _ _ _) m r f g D
      (fun i => (ih i).2.2)).trans ?_
    rw [Nat.cast_add_one]
    linarith

theorem advantage (p : Comparison u v J W K κ) (q : ∀ i j, 1/2 ≤ ‖⟪u i,u j⟫_ℂ‖)
    (c0 : 0 < c) (c1 : c ≤ 1) (h : Decides u v (ready J W κ) L c N a b) :
    (a-b)^2 ≤ 4*N*pay K κ c L := by
  obtain ⟨A,B,d⟩ := history p q c0 c1 h
  have da := Real.sq_sqrt A.1
  have db := Real.sq_sqrt B.1
  have ea := Real.sq_sqrt (sub_nonneg.mpr A.2)
  have eb := Real.sq_sqrt (sub_nonneg.mpr B.2)
  have z : (√a-√b)^2 ≤ gap a b := by
    unfold gap
    nlinarith only [da,db,ea,eb,sq_nonneg (√(1-a)-√(1-b))]
  have r : (√a+√b)^2 ≤ 4 := by nlinarith [A.2,B.2,sq_nonneg (√a-√b)]
  rw [show a-b=(√a+√b)*(√a-√b) by linarith,mul_pow]
  have := mul_le_mul r (z.trans d) (sq_nonneg _) (by norm_num)
  linarith

end ModularTime.Depth

