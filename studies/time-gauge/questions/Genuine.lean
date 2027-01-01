import Uneven

/- Questions about real quantum states, and not about one state that never changes. Everything is taken from the theorems on an unchanging universe that do not use its state. This fits general relativity with dust: there every state of the geometry gives one solution of all constraints, and a question asked at one time of the dust turns solutions into solutions. -/
namespace Genuine
open Typical Boundless Bare Enough Beats Chance Generate Solved Stretched Matrix Filter Topology Untold Uneven Charts Carried Lawful Bound
open scoped InnerProductSpace ContDiff

section questions
variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k n : ℕ}

/-- **What the bare set of the questions fixes.** Let somebody know nothing but the set of the questions, without order and without numbers, and how much each two of them differ. The time `t` fits these differences. Every time `t'` that fits them, with a symmetry `V'` that moves the questions along in this time, is the time `t` up to the zero point, the unit and the direction, and `V'` does to every state with a sharp reading the same as `V`, up to a number. And a change of description that keeps the questions is a number on what they show.
    This is what `Bare.Tells` says without a state of the universe. -/
def Fixes (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (c : Fin k → D) : Prop :=
  (∀ (R : Type) (t : R → ℝ), Function.Bijective t → (∃ κ, Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t) ∧ ∀ (κ : ℝ) (t' : R → ℝ) (E' : ℝ → J →ₗ[ℂ] J) (V' : ℝ → J →ₗᵢ[ℂ] J),
    Solely.Account (fun r => ask V ι c (t r)) (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t' E' V' →
      ∃ b s : ℝ, s ≠ 0 ∧ (∀ r, t' r = b + s * t r) ∧ ∃ z : ℝ → ℂ, ∀ x y φ, ask V ι c y φ = φ → V' (s * x) φ = z x • V x φ) ∧
  ∀ W : J →L[ℂ] J, (∀ t x, W (ask V ι c t x) = ask V ι c t (W x)) → ∃ z : ℂ, ∀ Ψ t, ask V ι c t (W Ψ) = z • ask V ι c t Ψ

/-- To tell time and law is to see a state change, and this. -/
theorem split {c : Fin k → D} : Tells V ι ψ c ↔ Time V ι ψ c ∧ Fixes V ι c := Iff.rfl

theorem det_line {d : Fin n → D} (h : (gram d).det ≠ 0) (c : Fin n → D) : {δ : ℝ | ¬(gram (d + (δ : ℂ) • c)).det ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := Concur.quad d c d c
  have e : ∀ z : ℝ, S.det.eval (z : ℂ) = (gram (d + (z : ℂ) • c)).det := fun z => by
    rw [← show Concur.cross (d + (z : ℂ) • c) (d + (z : ℂ) • c) = gram (d + (z : ℂ) • c) from rfl, ← hS, ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
  have p0 : S.det ≠ 0 := fun z => h (by
    have := e 0
    rw [z, Polynomial.eval_zero, Complex.ofReal_zero, zero_smul, add_zero] at this
    exact this.symm)
  refine ((S.det.roots.toFinset.finite_toSet).preimage (Complex.ofReal_injective.injOn)).subset fun z hz => ?_
  have : S.det.eval (z : ℂ) = 0 := (e z).trans (not_not.mp hz)
  simpa [p0] using this

theorem det_scale {c : Fin n → D} (h : (gram c).det ≠ 0) {z : ℝ} (z0 : z ≠ 0) : (gram ((z : ℂ) • c)).det ≠ 0 := by
  have e : gram ((z : ℂ) • c) = ((z : ℂ) * z) • gram c := by
    ext i j
    show ⟪(z : ℂ) • c i, (z : ℂ) • c j⟫_ℂ = (z : ℂ) * z * ⟪c i, c j⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_assoc]
  have : (z : ℂ) ≠ 0 := by exact_mod_cast z0
  rw [e, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero this this)) h

/-- A firm property of one question is a firm property of the whole list. -/
theorem pull {S : Type*} {k : S → ℕ} {s : S} {A : (Fin (k s) → D) → Prop} (h : Firm A) : Firm fun q : ∀ s, Fin (k s) → D => A (q s) := by
  classical
  obtain ⟨⟨d, hd⟩, li⟩ := h
  exact ⟨⟨Function.update (fun _ _ => 0) s d, by show A (Function.update (fun _ _ => 0) s d s); rwa [Function.update_self]⟩, fun q hq c => li (q s) hq (c s)⟩

variable (w : World V ι U H ψ)
include w

/-- There is always a rule that says what is the same state of the rest at different readings. No state of the universe is needed for this. -/
theorem rule {c : Fin k → D} : ∃ P : ℝ → Yes c →ₗᵢ[ℂ] J, Rule (ask V ι c) Set.univ P ∧ ∀ u, P 0 u = ι u := by
  have w₀ : World V ι U H 0 := { w with still := fun _ _ => rfl }
  have E0 : ∀ x, ask V ι c 0 x = (LinearMap.range (put ι c).toLinearMap).starProjection x := fun x => by
    show V 0 ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-0) x)) = _
    rw [neg_zero, w.none, w.none]
  have : CompleteSpace (Yes c) := FiniteDimensional.complete ℂ _
  obtain ⟨P, h, φ, p, a, b, -⟩ := core w₀ (Yes c).subtypeₗᵢ (asks w c) (moves w c) (fun u => by rw [E0]; exact Submodule.starProjection_eq_self_iff.mpr ⟨u, rfl⟩)
    (fun x hx => by rw [E0] at hx; exact Submodule.starProjection_eq_self_iff.mp hx) (φ₀ := 0) (fun v => inner_zero_left _)
  exact ⟨P, a, b⟩

theorem fixes {c : Fin (k + 1) → D} (d : (gram c).det ≠ 0) (g : Good 0 (products V ι c)) (l : Far V ι c) : Fixes V ι c := by
  obtain ⟨P, rule, P0⟩ := rule w (c := c)
  have wh := whole w d g P0
  refine ⟨fun R t bij => ⟨(untold w l bij fun _ => rfl).1, fun κ t' E' V' a' => ?_⟩, fun W keep => ?_⟩
  · obtain ⟨⟨κ₀, f⟩, -⟩ := untold w l bij (Q := fun r => asked V ι c (t r)) fun _ => rfl
    have a : Solely.Account (fun r => ask V ι c (t r)) (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ₀ t (ask V ι c) V := ⟨f, fun _ => rfl, moves w c⟩
    obtain ⟨b, s, hs, e, z, hz⟩ := Solely.alone (asks w c) rule wh a a'
    have r : 0 < κ₀ / κ := div_pos f.pos a'.fits.pos
    refine ⟨b, s, by rcases hs with h | h <;> rw [h] <;> [exact r.ne'; exact (neg_lt_zero.mpr r).ne], e, z, fun x y φ hφ => ?_⟩
    obtain ⟨u, rfl⟩ := rule.onto y φ hφ
    exact hz x y u
  · obtain ⟨z, -, hz⟩ := nothing_free (asks w c) rule wh keep
    exact ⟨z, hz⟩

omit w in
theorem det_firm {f : Fin n → D} (h : LinearIndependent ℂ f) : Firm fun c : Fin n → D => (gram c).det ≠ 0 := ⟨⟨f, gram_ne h⟩, fun _ hd c => (det_line hd c).countable⟩

theorem steps_free {x : D} (hx : Away V ι x) : LinearIndependent ℂ fun j : Fin n => U ((j : ℕ) : ℝ) x := Fintype.linearIndependent_iff.mpr fun v hv => congrFun (Concur.clear w hx (f := fun j : Fin n => (j : ℕ)) (g := fun j : Fin 0 => (j : ℕ)) (y := 0) Fin.val_injective (fun _ j => j.elim0) (by
  have := congrArg ι hv
  simpa only [map_sum, map_smul, w.stays, map_zero, Finset.univ_eq_empty, Finset.sum_empty] using this))

theorem far_one {x : D} (hx : Away V ι x) (n : ℕ) : Far V ι (fun _ : Fin (n + 1) => x) := by
  by_contra h
  obtain ⟨s, inf, hs⟩ := AllOrNone.returns w h
  exact hx s inf (hs 0)

theorem good_firm {x : D} (hx : Away V ι x) (n : ℕ) : Firm fun c : Fin (n + 1) → D => Good 0 (products V ι c) := ⟨found w (far_one w hx 0) n, fun _ hd c => (Decided.leaves hd c).countable⟩

theorem far_firm {x : D} (hx : Away V ι x) (n : ℕ) : Firm fun c : Fin (n + 1) → D => Far V ι c := ⟨⟨_, far_one w hx n⟩, fun _ hd c => turn (P := fun q => Far V ι q) (fun _ _ z0 q => far_scale q z0) (far_line w hd c)⟩

theorem two_firm {x : D} (hx : Away V ι x) {S : Type*} (k : S → ℕ) (s s' : S) : ∃ A : (∀ s, Fin (k s + 2) → D) → Prop, Firm A ∧ ∀ q, A q → s ≠ s' → Two V ι (q s) (q s') := by
  classical
  by_cases ne : s = s'
  · exact ⟨fun _ => True, ⟨⟨0, trivial⟩, fun _ _ _ => by simp⟩, fun _ _ h => absurd ne h⟩
  · obtain ⟨O, -, de, li, h⟩ := ties w hx (Nat.succ_pos (k s + 1)) (Nat.succ_pos (k s' + 1)) (ContinuousLinearMap.proj (R := ℂ) (φ := fun s => Fin (k s + 2) → D) s) (ContinuousLinearMap.proj s') fun (c : Fin (k s + 2) → D) (c' : Fin (k s' + 2) → D) => by
      let z : ∀ s, Fin (k s + 2) → D := fun _ _ => 0
      refine ⟨Function.update (Function.update z s' c') s c, Function.update_self (β := fun s => Fin (k s + 2) → D) s c _, ?_⟩
      show Function.update (Function.update z s' c') s c s' = c'
      rw [Function.update_of_ne (Ne.symm ne), Function.update_self]
    exact ⟨fun d => d ∈ O, ⟨de.nonempty, fun d hd c => (li d hd c).countable⟩, fun d hd _ => h d hd⟩

omit w in
/-- What makes finitely many questions fix a law, and one time. -/
def Ready (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) {S : Type*} {k : S → ℕ} (q : ∀ s, Fin (k s + 2) → D) : Prop :=
  (∀ s, ((gram (q s)).det ≠ 0 ∧ Good 0 (products V ι (q s))) ∧ Far V ι (q s)) ∧ ∀ s s', s ≠ s' → Two V ι (q s) (q s')

omit w in
theorem Ready.scale {S : Type*} {k : S → ℕ} {q : ∀ s, Fin (k s + 2) → D} (f : Ready V ι q) {z : ℝ} (z0 : z ≠ 0) : Ready V ι ((z : ℂ) • q) :=
  ⟨fun s => ⟨⟨det_scale (f.1 s).1.1 z0, good_scale (f.1 s).1.2 z0⟩, far_scale (f.1 s).2 z0⟩, fun s s' ne => two_scale (f.2 s s' ne) z0⟩

theorem Ready.fixes {S : Type*} {k : S → ℕ} {q : ∀ s, Fin (k s + 2) → D} (f : Ready V ι q) : (∀ s, Fixes V ι (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime V ι (q s) (q s') :=
  ⟨fun s => Genuine.fixes w (f.1 s).1.1 (f.1 s).1.2 (f.1 s).2, fun s s' ne => (Jointly.exactly w (f.1 s).2 (f.1 s').2).mpr (f.2 s s' ne)⟩

theorem one_firm {x : D} (hx : Away V ι x) {S : Type*} (k : S → ℕ) (s : S) : Firm fun q : ∀ s, Fin (k s + 2) → D => ((gram (q s)).det ≠ 0 ∧ Good 0 (products V ι (q s))) ∧ Far V ι (q s) :=
  pull (k := fun s => k s + 2) (A := fun c => ((gram c).det ≠ 0 ∧ Good 0 (products V ι c)) ∧ Far V ι c) (((det_firm (steps_free w hx)).and (good_firm w hx (k s + 1))).and (far_firm w hx (k s + 1)))

/-- **Almost all questions, without a state.** Let one state never come back under the motion `V`. Take finitely many questions, each with two or more "yes" states. Add to them any amount of some fixed questions. For all amounts but countably many the bare set of each of the sums fixes its time and its law, and any two of them share one time. No state of the universe is chosen, and none has to stay the same. -/
theorem many {x : D} (hx : Away V ι x) {S : Type*} [Fintype S] (k : S → ℕ) :
    Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Fixes V ι (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime V ι (q s) (q s')} := by
  choose A fA hA using fun p : S × S => two_firm w hx k p.1 p.2
  have f := (Firm.all fun s => one_firm w hx k s).and (Firm.all fA)
  have r : Sure {q : ∀ s, Fin (k s + 2) → D | Ready V ι q} := f.sure (Q := fun q => Ready V ι q) (fun q hq => ⟨hq.1, fun s s' ne => hA (s, s') q (hq.2 _) ne⟩) fun _ _ z0 q => q.scale z0
  exact r.mono fun q hq => Ready.fixes w hq

end questions

section dust
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [T2Space X] {n : WithTop ℕ∞} {P : Set (OpenPartialHomeomorph X E)}
  {V : (X → ℝ) → J →ₗᵢ[ℂ] J} {U : (X ≃ₜ X) → J →ₗᵢ[ℂ] J}

/-- **A solution of all constraints with dust.** It gives a state of the geometry for every time `T` of the dust, which may differ from place to place. If the dust goes on by `N p` at each place `p`, the state changes by `V N`. -/
def Solution (P : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (V : (X → ℝ) → J →ₗᵢ[ℂ] J) (Ψ : (X → ℝ) → J) : Prop := ∀ T N, Smooth P n T → Smooth P n N → Ψ (T + N) = V N (Ψ T)

/-- The question `Q` about the geometry, asked at the time `T₁` of the dust. -/
def at_ (V : (X → ℝ) → J →ₗᵢ[ℂ] J) (Q : J →ₗ[ℂ] J) (T₁ : X → ℝ) (Ψ : (X → ℝ) → J) : (X → ℝ) → J := fun T => V (T + (-1 : ℝ) • T₁) (Q (Ψ T₁))

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- **A question at a time of the dust respects all constraints**: it turns solutions into solutions. -/
theorem respects (w : Constraints P n V U) (Q : J →ₗ[ℂ] J) {T₁ : X → ℝ} (h : Smooth P n T₁) (Ψ : (X → ℝ) → J) : Solution P n V (at_ V Q T₁ Ψ) := fun T N hT hN => by
  show V (T + N + (-1 : ℝ) • T₁) _ = V N (V (T + (-1 : ℝ) • T₁) _)
  rw [← w.add hN (smooth_add hT (smooth_smul h _)), show T + N + (-1 : ℝ) • T₁ = N + (T + (-1 : ℝ) • T₁) by abel]

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- Seen from the time `T₀` of the dust, the question `c`, asked when the dust has gone on by `s N`, is the question that the theorems of this study move by `-s`. -/
theorem seen (w : Constraints P n V U) {Ψ : (X → ℝ) → J} (sol : Solution P n V Ψ) {T₀ N : X → ℝ} (h₀ : Smooth P n T₀) (hN : Smooth P n N) {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {ι : D →ₗᵢ[ℂ] J} {k : ℕ} (c : Fin k → D) (s : ℝ) :
    at_ V (ask (run V N) ι c 0) (T₀ + s • N) Ψ T₀ = ask (run V N) ι c (-s) (Ψ T₀) := by
  have m := w.motion hN
  show V (T₀ + (-1 : ℝ) • (T₀ + s • N)) (run V N 0 ((LinearMap.range (put ι c).toLinearMap).starProjection (run V N (-0) (Ψ (T₀ + s • N))))) = run V N (-s) ((LinearMap.range (put ι c).toLinearMap).starProjection (run V N (- -s) (Ψ T₀)))
  rw [neg_zero, m.none, m.none, neg_neg, sol T₀ (s • N) h₀ (smooth_smul hN s), show T₀ + (-1 : ℝ) • (T₀ + s • N) = (-s) • N by ext p; show T₀ p + -1 * (T₀ p + s * N p) = -s * N p; ring]
  rfl

/-- **The geometry of space tells the time of the dust.** Take general relativity with dust at every place, in the form with energy densities that commute. Let the dust go on by different amounts at different places, any number of times the same uneven step `N`. Take finitely many questions about the geometry alone, each with two or more "yes" states, and ask each of them at all these times.
    Take away the times and the order. Then for almost all questions the bare set that is left fixes the time of the dust, up to the zero point, the unit and the direction, and how the geometry changes. And all the questions tell one time. This holds for ever. -/
theorem geometry [CompleteSpace J] [PreconnectedSpace X] [Nontrivial J] (w : Constraints P n V U) (one : 1 ≤ n) (all : ∀ p, ∀ W ∈ 𝓝 p, ∀ z, Empty P n V W z → z = 0) {N : X → ℝ} (hN : Smooth P n N) {p q : X} (h : N p ≠ N q) {S : Type*} [Fintype S] (k : S → ℕ) :
    Sure {q : ∀ s, Fin (k s + 2) → Dom (run V N) | (∀ s, Fixes (run V N) (ins (run V N)) (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (run V N) (ins (run V N)) (q s) (q s')} := by
  have m := w.motion hN
  obtain ⟨x, x0⟩ : ∃ x : Dom (run V N), (x : J) ≠ 0 := by
    by_contra no
    push_neg at no
    obtain ⟨z, hz⟩ := exists_ne (0 : J)
    refine hz ?_
    have : z ∈ closure (Set.range (ins (run V N))) := m.all z
    rwa [show Set.range (ins (run V N)) = {0} from Set.eq_singleton_iff_unique_mem.mpr ⟨⟨0, map_zero _⟩, by rintro _ ⟨x, rfl⟩; exact no x⟩, closure_singleton] at this
  exact many (world m.none m.add m.cont (ψ := 0) fun _ _ => rfl) (x := x) (fun _ inf => dust w one all hN h x0 inf) k

end dust

#print axioms split
#print axioms fixes
#print axioms many
#print axioms respects
#print axioms seen
#print axioms geometry
end Genuine
