import Sharedtime

/- **Several bodies taken together as one.** In `Askeach` the bodies are asked for a state of their own one after the other. So one can object that the change of a body in the histories comes from these questions and not from the light. Here the bodies are not asked one by one. All of them together are one body (`whole`), and only this whole has a state of its own in each history. It may be a state in which the bodies are entangled with each other.

If no two states of the whole have the same energy (`Apart`), and light that acts on one of the bodies leaves none of its states alone, then the light leaves no state of the whole alone (`crowd_wakes`). So the whole changes in every unchanging state (`crowd_time`), and there are such universes with two different atoms (`different_atoms`). There the change is not an effect of asking the atoms separately.

If two states of the whole have the same energy, this can fail. Two equal atoms have the state `odd`. The light does nothing to it (`odd_untouched`), so the pair can stay in this state, and then nothing about the whole changes. For equal atoms in this state the change that `Commontime.one_time` finds in each of them comes from the questions alone. The last theorem is about another exception, a level that the light does not reach (`dark_level`). -/
namespace Wholebody
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves)
open Waveclocks (Field law)
open Truelight (glow)
open Friedmann (step step_at)
open Waveclocks (beside)
open Sharedtime (Together together)
open Standstill Restless Onlyeven Samepitch Anylight Bodylaw Eachbody Askeach Commontime Strongstate Twobodies

section crowd
variable {κ : Type*} {β : Type} [Fintype β] {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)}

/-- **No two states have the same energy.** Two states that the energy `H` multiplies by the same number are the same up to a factor. -/
def Apart (H : W →L[ℂ] W) : Prop := ∀ (c : ℂ) (x y : W), H x = c • x → H y = c • y → x ≠ 0 → ∃ d : ℂ, y = d • x

/-- **In a state of the whole with one energy, each body has a state of its own**, if no two states of the whole have the same energy. -/
theorem own_level (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) [∀ b, FiniteDimensional ℂ (Q b)] {h : ∀ b, Q b →L[ℂ] Q b} (sym : ∀ b, adjoint (h b) = h b) (A : Apart (∑ b, E b (h b))) {q : W} (one : ‖q‖ = 1) {c : ℂ} (hq : (∑ b, E b (h b)) q = c • q) (b : β) : ∃ p : Q b, ‖p‖ = 1 ∧ E b (step p p) q = q := by
  have q0 : q ≠ 0 := fun z => by rw [z, norm_zero] at one; exact zero_ne_one one
  have sy : (h b : Q b →ₗ[ℂ] Q b).IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (sym b)
  let u := sy.eigenvectorBasis rfl
  let r := sy.eigenvalues rfl
  have lev : ∀ j, h b (u j) = (r j : ℂ) • u j := sy.apply_eigenvectorBasis rfl
  have com : ∀ j, acts (h b) (step (u j) (u j)) = 0 := fun j => ContinuousLinearMap.ext fun v => by
    show h b (step (u j) (u j) v) - step (u j) (u j) (h b v) = 0
    have s : ⟪u j, h b v⟫_ℂ = (r j : ℂ) * ⟪u j, v⟫_ℂ := by
      rw [← adjoint_inner_left, sym, lev, inner_smul_left, Complex.conj_ofReal]
    rw [step_at, step_at, map_smul, lev, s, smul_smul, mul_comm, sub_self]
  have num : ∀ j, ∃ d : ℂ, E b (step (u j) (u j)) q = d • q := fun j => by
    refine A c q _ hq ?_ q0
    have k := congrArg (fun X : W →L[ℂ] W => X q) (only_own hE apart h b (step (u j) (u j)))
    rw [com j, show E b 0 = 0 by simpa using (hE b).smul 0 0] at k
    have l : (∑ b, E b (h b)) (E b (step (u j) (u j)) q) - E b (step (u j) (u j)) ((∑ b, E b (h b)) q) = 0 := k
    rw [sub_eq_zero.mp l, hq, map_smul]
  choose d hd using num
  have all : ∑ j, d j = 1 := by
    have k : ∑ j, E b (step (u j) (u j)) q = q := by
      rw [← ContinuousLinearMap.sum_apply, ← Ownsplit.sum_inside (hE b), Ownsplit.steps_one, (hE b).one, ContinuousLinearMap.one_apply]
    simp only [hd] at k
    rw [← Finset.sum_smul] at k
    exact smul_left_injective ℂ q0 (k.trans (one_smul ℂ q).symm)
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra none
    push_neg at none
    rw [Finset.sum_eq_zero fun j _ => none j] at all
    exact zero_ne_one all
  have un : ‖u j‖ = 1 := u.orthonormal.1 j
  have t := Ownsplit.ask_twice (hE b) un q
  rw [hd, map_smul, hd, smul_smul] at t
  have e := smul_left_injective ℂ q0 t
  exact ⟨u j, un, by rw [hd, mul_right_cancel₀ hj (e.trans (one_mul (d j)).symm), one_smul]⟩

omit [Fintype β] in
/-- What a sum of terms for all bodies does to a state in which the body `b` is in the state `p`: if it only multiplies the state by a number, its term for the body `b` only multiplies `p` by a number. -/
theorem own_term [Fintype β] (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) (Y : ∀ b, Q b →L[ℂ] Q b) {q : W} (q0 : q ≠ 0) {y : ℂ} (hq : (∑ b, E b (Y b)) q = y • q) {b : β} {p : Q b} (own : E b (step p p) q = q) : ∃ x : ℂ, Y b p = x • p := by
  classical
  refine ⟨⟪p, Y b p⟫_ℂ, sub_eq_zero.mp ?_⟩
  set u := Y b p - ⟪p, Y b p⟫_ℂ • p with hu
  set Z : Q b →L[ℂ] Q b := 1 - step p p with hZ
  have Zq : E b Z q = 0 := by
    have k := (hE b).add Z (step p p)
    rw [hZ, sub_add_cancel, (hE b).one] at k
    have l := congrArg (fun X : W →L[ℂ] W => X q) k
    have l' : q = E b (1 - step p p) q + E b (step p p) q := l
    rw [own] at l'
    exact left_eq_add.mp (l'.trans (add_comm _ _))
  have each : ∀ c, c ≠ b → E b Z (E c (Y c) q) = 0 := fun c ne => by
    rw [← ContinuousLinearMap.mul_apply, apart b c (Ne.symm ne), ContinuousLinearMap.mul_apply, Zq, map_zero]
  have K : E b (step p u) q = 0 := by
    have k := congrArg (fun v => E b Z v) hq
    simp only [map_smul, Zq, smul_zero, ContinuousLinearMap.sum_apply, map_sum] at k
    rw [Finset.sum_eq_single b (fun c _ ne => each c ne) fun no => absurd (Finset.mem_univ b) no] at k
    have e : step p u = Z * Y b * step p p := ContinuousLinearMap.ext fun v => by
      rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, step_at, step_at, map_smul, map_smul, hZ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, step_at, hu]
    rw [e, (hE b).mul, (hE b).mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, own]
    exact k
  have t : E b (step u p * step p u) q = ⟪u, u⟫_ℂ • q := by
    have e : step u p * step p u = ⟪u, u⟫_ℂ • step p p := ContinuousLinearMap.ext fun v => by
      rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, step_at, step_at, step_at, inner_smul_right, smul_smul, mul_comm]
    rw [e, (hE b).smul, ContinuousLinearMap.smul_apply, own]
  rw [(hE b).mul, ContinuousLinearMap.mul_apply, K, map_zero] at t
  exact inner_self_eq_zero.mp ((smul_eq_zero.mp t.symm).resolve_right q0)

omit [∀ b, CompleteSpace (Q b)] in
/-- The force on the whole is the sum of the forces on the bodies. -/
theorem force_sum [∀ b, CompleteSpace (Q b)] (hE : ∀ b, Inside (E b)) (a : ∀ b, κ → Q b →L[ℂ] Q b) (s : Finset κ) (f : κ → ℝ) (v : ℝ) (z : κ → ℂ) : force (fun k => ∑ b, E b (a b k)) s f v z = ∑ b, E b (force (a b) s f v z) := by
  simp only [force, Ownsplit.sum_inside (hE _), (hE _).smul, Finset.smul_sum]
  exact Finset.sum_comm

/-- **If no two states of the whole have the same energy, light that wakes each of the bodies wakes the whole.** Take any finite number of bodies with finitely many levels. Light that acts on one of them leaves none of its states alone (`Wakes`). Then light that acts on the whole leaves no state of the whole alone, also no state in which the bodies are entangled. -/
theorem crowd_wakes (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) [∀ b, FiniteDimensional ℂ (Q b)] {h : ∀ b, Q b →L[ℂ] Q b} (sym : ∀ b, adjoint (h b) = h b) (A : Apart (∑ b, E b (h b))) {a : ∀ b, κ → Q b →L[ℂ] Q b} {s : Finset κ} {f : κ → ℝ} {v : ℝ} (wakes : ∀ b, Wakes (h b) (a b) s f v) : Wakes (∑ b, E b (h b)) (fun k => ∑ b, E b (a b k)) s f v := fun q one z e1 e2 e3 => by
  have q0 : q ≠ 0 := fun z => by rw [z, norm_zero] at one; exact zero_ne_one one
  obtain ⟨c, e1⟩ := e1
  obtain ⟨y, e2⟩ := e2
  obtain ⟨y', e3⟩ := e3
  rw [force_sum hE] at e2 e3 ⊢
  rw [map_sum, Finset.sum_congr rfl fun b _ => ((hE b).star _).symm] at e3
  refine Finset.sum_eq_zero fun b _ => ?_
  obtain ⟨p, p1, own⟩ := own_level hE apart sym A one e1 b
  rw [wakes b p p1 z (own_term hE apart h q0 e1 own) (own_term hE apart _ q0 e2 own) (own_term hE apart _ q0 e3 own)]
  simpa using (hE b).smul 0 0

omit [CompleteSpace W] in
/-- **The whole as one body.** -/
theorem whole [CompleteSpace W] [FiniteDimensional ℂ W] {H : W →L[ℂ] W} {R : ℝ → W ≃ₗᵢ[ℂ] W} (hR : Lone H R) (g : κ → W →L[ℂ] W) (s : Finset κ) : Bodies (Q := fun _ : Unit => W) (fun _ X => X) (fun _ => R) (fun _ => H) (fun _ => g) R g s where
  inside _ := inside_self
  apart b b' ne := absurd (Subsingleton.elim b b') ne
  free _ t X z := ((R t).apply_symm_apply (X (R t z))).symm
  energy _ := ⟨hR.good.1, hR.sym 0, law_back hR⟩
  cont := hR.good.1
  begins v := hR.start v
  feels _ _ _ _ := rfl

/-- **In every unchanging state the whole changes, although its bodies are not asked one by one.** Take any finite number of bodies with finitely many levels that do not act on each other. No two states of the whole have the same energy, and light with the frequency of the wave `i` that acts on one of the bodies leaves none of its states alone. Then there is a number `c > 0` with the property of `Commontime.one_time`, for the whole as one body: for every state of light and bodies that never changes there are histories with one classical wave each, in which the whole has a state of its own and which show together what the state shows about the whole. In every selection of them something about the whole changes by more than `c` times the strength with which the light acts on it. -/
theorem crowd_time [Countable κ] [DecidableEq κ] [FiniteDimensional ℂ W] (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) [∀ b, FiniteDimensional ℂ (Q b)] {h : ∀ b, Q b →L[ℂ] Q b} (sym : ∀ b, adjoint (h b) = h b) (A : Apart (∑ b, E b (h b))) (a : ∀ b, κ → Q b →L[ℂ] Q b) {s : Finset κ} {f : κ → ℝ} (pos : ∀ k ∈ s, 0 < f k) {i : κ} (hi : i ∈ s) (wakes : ∀ b, Wakes (h b) (a b) s f (f i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
      Lone (∑ b, E b (h b)) R → (Evolves (law f R) U fun _ => glow (fun k => ∑ b, E b (a b k)) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → W), Common f R U (fun k => ∑ b, E b (a b k)) (Q := fun _ : Unit => W) (fun _ X => X) (fun _ k => ∑ b, E b (a b k)) N s Φ T δ χ w ρ (fun j _ => q j) ∧
        ∀ S : Finset J, ∃ X : W →L[ℂ] W, ‖X‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c * ∑ j ∈ S, might (fun k => ∑ b, E b (a b k)) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 - δ < change U χ S (beside X) t := by
  obtain ⟨c, c0, all⟩ := one_time (W := W) (Q := fun _ : Unit => W) pos (fun _ => ∑ b, E b (h b)) (fun _ k => ∑ b, E b (a b k)) hi (G := ∑ k ∈ s, ‖∑ b, E b (a b k)‖) (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun _ => le_rfl
  refine ⟨c (), c0 (), fun δ δ0 T₀ => ?_⟩
  obtain ⟨T, T1, T0, N₀, all⟩ := all δ δ0 T₀
  refine ⟨T, T1, T0, N₀, fun R U N Φ hR hU one rest big => ?_⟩
  obtain ⟨J, y, χ, w, ρ, q, C, more⟩ := all (fun _ X => X) (fun _ => R) R (fun k => ∑ b, E b (a b k)) U N Φ (whole hR _ s) le_rfl hU one rest big
  exact ⟨J, y, χ, w, ρ, fun j => q j (), C, more () (crowd_wakes hE apart sym A wakes)⟩

end crowd

section pair
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Two bodies side by side: no two states of the pair have the same energy, if the sums of a level of the first body and a level of the second one are all different. -/
theorem pair_apart {h₁ h₂ : Twobodies.One n →L[ℂ] Twobodies.One n} {e₁ e₂ : n → ℂ} (l₁ : ∀ c, h₁ (EuclideanSpace.single c 1) = e₁ c • EuclideanSpace.single c 1) (l₂ : ∀ c, h₂ (EuclideanSpace.single c 1) = e₂ c • EuclideanSpace.single c 1) (diff : ∀ i j k l, e₁ i + e₂ j = e₁ k + e₂ l → i = k ∧ j = l) : Apart (left h₁ + right h₂) := fun c x y hx hy x0 => by
  have one : ∀ {h : Twobodies.One n →L[ℂ] Twobodies.One n} {e : n → ℂ}, (∀ c, h (EuclideanSpace.single c 1) = e c • EuclideanSpace.single c 1) → ∀ k j, h (EuclideanSpace.single k 1) j = if j = k then e k else 0 := fun l k j => by
    rw [l]
    show _ * (EuclideanSpace.single k (1 : ℂ) : Twobodies.One n) j = _
    rw [EuclideanSpace.single_apply]
    split_ifs <;> simp
  have at_ : ∀ (v : Pair n) i j, (left h₁ + right h₂) v i j = (e₁ i + e₂ j) * v i j := fun v i j => by
    show left h₁ v i j + right h₂ v i j = _
    rw [left_entries, right_at, entries h₂ (v i)]
    simp only [one l₁, one l₂, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have lev : ∀ v : Pair n, (left h₁ + right h₂) v = c • v → ∀ i j, v i j ≠ 0 → e₁ i + e₂ j = c := fun v hv i j no => by
    have k := at_ v i j
    rw [hv] at k
    exact (mul_right_cancel₀ no (show c * v i j = _ from k)).symm
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra none
    push_neg at none
    exact x0 (by ext i j; exact none i j)
  refine ⟨y i j / x i j, ?_⟩
  ext k l
  show y k l = y i j / x i j * x k l
  by_cases s : k = i ∧ l = j
  · rw [s.1, s.2, div_mul_cancel₀ _ hij]
  · have z : ∀ v : Pair n, (left h₁ + right h₂) v = c • v → v k l = 0 := fun v hv => by
      by_contra no
      exact s (diff k l i j ((lev v hv k l no).trans (lev x hx i j hij).symm))
    rw [z x hx, z y hy, mul_zero]

/-- **Two different atoms.** Each atom has two levels with the distance `ω b`. The distances are different, also up to the sign. Then no two states of the pair have the same energy. -/
theorem atoms_apart {ω : Bool → ℝ} (w0 : ∀ b, ω b ≠ 0) (ne : ω false ≠ ω true) (ne' : ω false ≠ -ω true) : Apart (∑ b, place (n := Bool) b (gap (ω b))) := by
  rw [Fintype.sum_bool, add_comm]
  refine pair_apart (gap_at _) (gap_at _) fun i j k l e => ?_
  have h0 := w0 false
  have h1 := w0 true
  have e' : (if i then ω false else 0) + (if j then ω true else 0) = (if k then ω false else 0) + (if l then ω true else 0) := by
    have k := congrArg Complex.re e
    simpa only [Complex.add_re, apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re] using k
  cases i <;> cases j <;> cases k <;> cases l <;> simp at e' ⊢ <;> first | exact h0 e' | exact h1 e' | exact h0 e'.symm | exact h1 e'.symm | exact ne e' | exact ne e'.symm | exact ne' (by linarith)

/-- **There are universes with two different atoms that change together, although nobody asks them separately.** Each atom has two levels with the distance `ω b` and acts on the wave `l` with the strength `r b`. The two distances are different, also up to the sign. Then there are closed universes in one state that never changes, in which the pair of the atoms as a whole has no state of its own, and in whose histories something about the pair changes by more than a fixed number (`Sharedtime.Together` for the pair as one body). -/
theorem different_atoms {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k l : κ} (kl : k ≠ l) (two : f k = 2) (fl : 0 < f l) {ω r : Bool → ℝ} (w0 : ∀ b, ω b ≠ 0) (ne : ω false ≠ ω true) (ne' : ω false ≠ -ω true) (r0 : ∃ b, r b ≠ 0) :
    ∃ (R : ℝ → Pair Bool ≃ₗᵢ[ℂ] Pair Bool) (c : ℝ), Lone (∑ b, place b (gap (ω b))) R ∧ 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ N : κ → ℕ, N₀ ≤ N l →
      ∃ (e : ℝ) (U : ℝ → Field κ (Field Unit (Pair Bool)) ≃ₗᵢ[ℂ] Field κ (Field Unit (Pair Bool))) (Φ : Field κ (Field Unit (Pair Bool))), |e| ≤ 1 ∧ Together (Q := fun _ : Unit => Pair Bool) f k l (fun _ X => X) (fun _ => ∑ b, place b (turnover (r b))) (later e R) N T δ c U Φ := by
  have symH : adjoint (∑ b, place (n := Bool) b (gap (ω b))) = ∑ b, place b (gap (ω b)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← (inside_place b).star, gap_sym]
  have act : ∑ b, place (n := Bool) b (turnover (r b)) ≠ 0 := fun z => by
    obtain ⟨b, rb⟩ := r0
    rw [Fintype.sum_bool, add_comm] at z
    have k : ∀ v : Pair Bool, ∀ i j, left (turnover (r false)) v i j + right (turnover (r true)) v i j = 0 := fun v i j => congrArg (fun X : Pair Bool →L[ℂ] Pair Bool => X v i j) z
    have k1 := k (WithLp.toLp 2 fun x => if x then EuclideanSpace.single true 1 else 0) false true
    have k2 := k (WithLp.toLp 2 fun x => if x then EuclideanSpace.single true 1 else 0) true false
    rw [left_entries, right_at, entries (turnover (r true))] at k1 k2
    simp [turnover_at] at k1 k2
    cases b
    · exact rb k1
    · exact rb k2
  obtain ⟨R, c, hR, all⟩ := together (Q := fun _ : Unit => Pair Bool) (E := fun _ X => X) (fun _ => inside_self) (fun b b' ne => absurd (Subsingleton.elim b b') ne) kl two fl (h := fun _ => ∑ b, place b (gap (ω b))) (fun _ => symH) (fun _ => ∑ b, place b (turnover (r b)))
    (fun _ => crowd_wakes inside_place place_apart (fun b => gap_sym (ω b)) (atoms_apart w0 ne ne') fun b => atom_wakes (w0 b) (fun _ _ => turnover_cross (r b)) (f l)) fun _ => act
  refine ⟨R, c, ?_, all⟩
  simpa using hR

end pair

section exceptions

/-- **The light does nothing to two equal atoms in the state `odd`.** The whole interaction gives zero there. -/
theorem odd_untouched (r : ℝ) : (∑ b, place (n := Bool) b (turnover r)) odd = 0 := by
  rw [Fintype.sum_bool]
  show (right (turnover r) + left (turnover r)) odd = 0
  rw [add_comm, odd_rests, turnover_cross, turnover_cross, add_zero, zero_smul]

/-- **A level that the light does not reach.** The matter has a state `q` with one energy, and the wave `i` neither lifts nor lowers it. The wave acts on other states of the matter. Then the condition `Wakes` does not hold. -/
theorem dark_level {κ : Type*} [DecidableEq κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {s : Finset κ} {i : κ} (hi : i ∈ s) {h : Q →L[ℂ] Q} {a : κ → Q →L[ℂ] Q} {q : Q} (one : ‖q‖ = 1) {c : ℂ} (hq : h q = c • q) (aq : a i q = 0) (aq' : adjoint (a i) q = 0) (ne : a i ≠ 0) : ¬ Wakes h a s f (f i) := fun wa => by
  have F : force a s f (f i) (fun k => if k = i then 1 else 0) = a i := by
    have mem : i ∈ s.filter fun k => f k = f i := Finset.mem_filter.mpr ⟨hi, rfl⟩
    have rest : ∀ k ∈ s.filter (fun k => f k = f i), k ≠ i → (if k = i then (1 : ℂ) else 0) • a k = 0 := fun k _ hk => by rw [if_neg hk]; exact zero_smul ℂ (a k)
    rw [force, Finset.sum_eq_single_of_mem i mem rest, if_pos rfl, one_smul]
  have z := wa q one (fun k => if k = i then 1 else 0) ⟨c, hq⟩ ⟨0, by rw [F, aq, zero_smul]⟩ ⟨0, by rw [F, aq', zero_smul]⟩
  rw [F] at z
  exact ne z

end exceptions

#print axioms own_level
#print axioms own_term
#print axioms force_sum
#print axioms crowd_wakes
#print axioms whole
#print axioms crowd_time
#print axioms pair_apart
#print axioms atoms_apart
#print axioms different_atoms
#print axioms odd_untouched
#print axioms dark_level
end Wholebody
