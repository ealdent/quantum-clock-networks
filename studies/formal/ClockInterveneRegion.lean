import Formal.ClockInterveneReflect

/-!
Exact compatibility of the three rates, and an explicit stationary
realization of every compatible pair p,q when r=p. Two extra modes
suffice. No environment grows with the requested precision.
-/
noncomputable section
namespace ClockNetwork.Intervene
open scoped ComplexConjugate
open Complex Finset

def root (p : ℝ) (b : Bool) : ℝ := if b then √p else √(1-p)

/-- The second index is one private qubit. -/
def seed (p : ℝ) : Ket Bool := fun b k => if k then root p b else 0

def goal (q t : ℝ) : Ket Bool := fun b k =>
  (root q b : ℂ) * ((if k then t else √(1-t^2) : ℝ) : ℂ)

variable {p q r t : ℝ}

theorem seed_prob (hp : 0 ≤ p) : prob (seed p) = p := by
  simp [seed, root, prob, mass, Real.mul_self_sqrt hp]

theorem seed_normal (hp : 0 ≤ p) (hu : p ≤ 1) : Normal (seed p) := by
  rw [Normal, seed_prob hp]
  simp [mass, seed, root, Real.mul_self_sqrt (sub_nonneg.mpr hu)]

theorem goal_mass (q : ℝ) (ht : |t| ≤ 1) (b : Bool) :
    mass (goal q t b) = (root q b)^2 := by
  have u := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs, one_pow] at u
  simp [goal, mass, Complex.normSq_ofReal,
    Real.mul_self_sqrt (sub_nonneg.mpr u)]
  ring

theorem goal_prob (hq : 0 ≤ q) (ht : |t| ≤ 1) : prob (goal q t) = q := by
  rw [prob, goal_mass _ ht]
  exact Real.sq_sqrt hq

theorem goal_normal (hq : 0 ≤ q) (hu : q ≤ 1) (ht : |t| ≤ 1) :
    Normal (goal q t) := by
  rw [Normal, goal_prob hq ht, goal_mass _ ht]
  simp [root, Real.sq_sqrt (sub_nonneg.mpr hu)]

theorem seed_goal (p q t : ℝ) :
    ip (seed p) (goal q t) = ((affinity p q * t : ℝ) : ℂ) := by
  simp [ip, innerPart, seed, goal, root, affinity]
  ring

theorem ratio (h : Compatible r p q) :
    ∃ t : ℝ, |t| ≤ 1 ∧ affinity p q * t = 1-2*r := by
  by_cases h0 : affinity p q = 0
  · have eq := h.overlap
    rw [h0, abs_nonpos_iff] at eq
    exact ⟨0, by norm_num, by rw [eq, mul_zero]⟩
  · have ha : 0 < affinity p q := lt_of_le_of_ne
      ((abs_nonneg _).trans h.overlap) (Ne.symm h0)
    exact ⟨(1-2*r)/affinity p q, by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr h.overlap, mul_div_cancel₀ _ h0⟩

def Plain (x : Ket Bool) : Prop := ∀ b k, conj (x b k) = x b k

theorem plain_ip {x y : Ket Bool} (a : Plain x) (b : Plain y) : ip x y = ip y x := by
  unfold Plain at a b
  simp [ip, innerPart, a, b, mul_comm]

theorem plain_seed (p : ℝ) : Plain (seed p) := by
  intro b k
  cases k <;> simp [seed]

theorem plain_goal (q t : ℝ) : Plain (goal q t) := by
  intro b k
  simp [goal]

theorem plain_mark {x : Ket Bool} (a : Plain x) : Plain (mark x) := by
  unfold Plain at a
  intro b k
  cases b <;> simp [mark, commands, a]

theorem plain_reflect {x y z : Ket Bool} (a : Plain x) (b : Plain y) (c : Plain z) :
    Plain ((mirror (x-y)).run z) := by
  unfold Plain at a b c
  have d : Plain (x-y) := by intro i k; simp [a,b]
  have e : conj (ip (x-y) z) = ip (x-y) z := by rw [ip_swap, plain_ip c d]
  intro i k
  change conj ((reflect (x-y) z) i k) = _
  simp only [mirror, reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
    map_div₀, map_ofNat, ip_swap (x-y) (x-y), e, a, b, c]

def chain {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (U : Contact A B) (V : Contact B C) : Contact A C where
  run x := V.run (U.run x)
  iso x y := by rw [V.iso, U.iso]
  neg x := by rw [U.neg, V.neg]

/-- An explicit common contact for every allowed triple. It fixes
the input exactly when r=p, which is stronger than fixing its occupation. -/
theorem implement (h : Compatible r p q) :
    ∃ (T : Contact Bool Bool) (x : Ket Bool), Normal x ∧ prob x = r ∧
      prob (T.run x) = p ∧ prob (T.run (mark x)) = q ∧ (r = p → T.run x = x) := by
  obtain ⟨t,ht,he⟩ := ratio h
  let x := seed r
  let y := seed p
  let z := goal q t
  let U := mirror (x-y)
  let v := U.run (mark x)
  let V := mirror (v-z)
  have hx : Normal x := seed_normal h.r0 h.r1
  have hy : Normal y := seed_normal h.p0 h.p1
  have hz : Normal z := goal_normal h.q0 h.q1 ht
  have send : U.run x = y := mirror_sends x y hx hy (plain_ip (plain_seed _) (plain_seed _))
  have eq : ip y v = ip y z := by
    calc
      ip y v = ip (U.run x) (U.run (mark x)) := by rw [send]
      _ = ip x (mark x) := U.iso _ _
      _ = ip y z := by
        rw [overlap hx, seed_prob h.r0, seed_goal, he]
  have keep : V.run y = y := by
    apply mirror_fixes
    rw [sub_ip, ← ip_swap y v, ← ip_swap y z, eq, sub_self]
  have real : Plain v := plain_reflect (plain_seed _) (plain_seed _) (plain_mark (plain_seed _))
  have odd : V.run v = z :=
    mirror_sends v z (output_normal U _ (marked hx)) hz (plain_ip real (plain_goal _ _))
  have even : (chain U V).run x = y := by change V.run (U.run x) = y; rw [send, keep]
  refine ⟨chain U V, x, hx, seed_prob h.r0, ?_, ?_, ?_⟩
  · rw [even]; exact seed_prob h.p0
  · change prob (V.run v) = q
    rw [odd]
    exact goal_prob h.q0 ht
  · intro e
    rw [even]
    exact congrArg seed e.symm

theorem stationary_region (p q : ℝ) :
    (∃ (T : Contact Bool Bool) (x : Ket Bool), Normal x ∧ T.run x = x ∧
       prob (T.run x) = p ∧ prob (T.run (mark x)) = q) ↔ Compatible p p q := by
  constructor
  · rintro ⟨T,x,hx,hfix,rfl,rfl⟩
    have h := born T x hx
    simpa only [hfix] using h
  · intro h
    obtain ⟨T,x,hx,_,hp,hq,hfix⟩ := implement h
    exact ⟨T,x,hx,hfix rfl,hp,hq⟩

end ClockNetwork.Intervene
