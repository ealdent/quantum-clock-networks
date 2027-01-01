import Askeach
import Everylevel

/- **Two atoms in the same light: the example.** First, bodies as in `Askeach.Bodies` exist for all energies and all interactions with the light (`bodies_there`). Then two bodies with the levels `n` each are put side by side (`Pair`, `left`, `right`). For an atom with two levels, light that acts on it does not leave any of its states alone, and there can be any number of waves (`atom_wakes`, `atom_bright`). But if two atoms are equal, there is a state `odd` of the pair that is left alone by both energies and by all common light (`odd_rests`, `pair_sleeps`). So a condition on the pair would leave out equal atoms, and a condition on each atom does not. Finally, a state in which each atom has a state of its own is never more than half in the state `odd` (`half_odd`). So histories in which each atom has a state of its own cannot show everything that the pair shows. -/
namespace Twobodies
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves drive)
open Friedmann (step step_at)
open Standstill Restless Onlyeven Samepitch Everystate Anylight Bodylaw Eachbody Askeach

section there
variable {κ : Type*} {β : Type} [Fintype β] [DecidableEq β] {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] [∀ b, FiniteDimensional ℂ (Q b)] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)}

omit [DecidableEq β] [∀ b, FiniteDimensional ℂ (Q b)] in
/-- Of a sum of terms for all bodies, only the term of the body `b` acts on this body. -/
theorem only_own (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) (Y : ∀ b, Q b →L[ℂ] Q b) (b : β) (X : Q b →L[ℂ] Q b) : acts (∑ c, E c (Y c)) (E b X) = E b (acts (Y b) X) := by
  rw [acts_total, Finset.sum_eq_single b (fun c _ ne => by rw [acts, apart c b ne, sub_self]) fun no => absurd (Finset.mem_univ b) no, (hE b).acts]

/-- A constant energy has a law, and this law has this energy. -/
theorem law_there {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {H : V →L[ℂ] V} (sym : adjoint H = H) : ∃ P : ℝ → V ≃ₗᵢ[ℂ] V, (Evolves (fun _ => LinearIsometryEquiv.refl ℂ V) P fun _ => H) ∧ ∀ v, Continuous fun t => P t v := by
  obtain ⟨P, hP, cont, -⟩ := Lawstands.fixed_law (U₀ := fun _ => LinearIsometryEquiv.refl ℂ V) (fun _ => continuous_const) sym
  exact ⟨P, hP, cont⟩

theorem law_back {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V] {H : V →L[ℂ] V} {P : ℝ → V ≃ₗᵢ[ℂ] V} (hP : Evolves (fun _ => LinearIsometryEquiv.refl ℂ V) P fun _ => H) (w : V) (t : ℝ) : HasDerivAt (fun t => (P t).symm w) (Complex.I • (P t).symm (H w)) t := by
  let A : ℝ → V →L[ℂ] V := fun t => ((P t).toContinuousLinearEquiv : V →L[ℂ] V)
  have dA : HasDerivAt A (-Complex.I • (H * A t)) t := each_state fun x => hP.moves x t
  have back : ∀ t x, star (A t) x = (P t).symm x := fun t x => ext_inner_right ℂ fun y => by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left]
    show ⟪x, P t y⟫_ℂ = _
    rw [← LinearIsometryEquiv.inner_map_map (P t) _ y, LinearIsometryEquiv.apply_symm_apply]
  have dS : HasDerivAt (fun t => star (A t)) (star (-Complex.I • (H * A t))) t := (starL' ℝ (A := V →L[ℂ] V)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t dA
  have k := ((ContinuousLinearMap.apply ℂ V w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t dS
  have e : star (-Complex.I • (H * A t)) = Complex.I • (star (A t) * H) := by
    rw [star_smul, star_mul, star_neg, show star Complex.I = -Complex.I from Complex.conj_I, neg_neg, ContinuousLinearMap.star_eq_adjoint H, hP.sym 0]
  rw [e] at k
  refine (k.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (back t w).symm)
  show Complex.I • star (A t) (H w) = _
  rw [back]

omit [DecidableEq β] in
/-- **Such bodies exist**, for all energies `h b` and all interactions `a b k` with the light. The energy of everything is the sum of the energies, and the interaction with the light is the sum of the interactions. -/
theorem bodies_there (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) {h : ∀ b, Q b →L[ℂ] Q b} (sym : ∀ b, adjoint (h b) = h b) (a : ∀ b, κ → Q b →L[ℂ] Q b) (s : Finset κ) :
    ∃ (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W), Bodies E P h a R (fun k => ∑ b, E b (a b k)) s := by
  choose P hP contP using fun b => law_there (sym b)
  have symH : adjoint (∑ b, E b (h b)) = ∑ b, E b (h b) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← (hE b).star, sym]
  obtain ⟨R, hR, contR⟩ := law_there symH
  exact ⟨P, R, hE, apart, fun b => own_law (hE b) (P := fun _ => LinearIsometryEquiv.refl ℂ (Q b)) (R := fun _ => LinearIsometryEquiv.refl ℂ W) (fun _ _ _ => rfl) hR (hP b) fun _ X => only_own hE apart h b X, fun b => ⟨contP b, sym b, law_back (hP b)⟩, contR, fun v => hR.start v, fun b k _ X => only_own hE apart (fun b => a b k) b X⟩

end there

section pair
variable {n : Type} [Fintype n]

/-- The states of one body with the levels `n`. -/
abbrev One (n : Type) [Fintype n] := EuclideanSpace ℂ n

/-- The states of two such bodies: a state of the second body for each level of the first one. -/
abbrev Pair (n : Type) [Fintype n] := PiLp 2 fun _ : n => One n

/-- What is done to the second body. -/
noncomputable def right (X : One n →L[ℂ] One n) : Pair n →L[ℂ] Pair n := LinearMap.mkContinuous
  { toFun := fun v => WithLp.toLp 2 fun i => X (v i)
    map_add' := fun v w => by ext i j; simp
    map_smul' := fun c v => by ext i j; simp } ‖X‖ fun v => by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm (v i)) 2

theorem right_at (X : One n →L[ℂ] One n) (v : Pair n) (i : n) : right X v i = X (v i) := rfl

theorem inside_right : Inside (right (n := n)) where
  add A B := ContinuousLinearMap.ext fun v => by ext i j; simp [right_at]
  smul c A := ContinuousLinearMap.ext fun v => by ext i j; simp [right_at]
  mul A B := ContinuousLinearMap.ext fun v => by ext i j; simp [right_at]
  star A := ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
    rw [adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [right_at, right_at, adjoint_inner_right]
  one := ContinuousLinearMap.ext fun v => by ext i j; simp [right_at]
  small A := LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

/-- The two bodies are exchanged. -/
noncomputable def swap : Pair n ≃ₗᵢ[ℂ] Pair n where
  toFun v := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => v j i
  invFun v := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => v j i
  left_inv v := rfl
  right_inv v := rfl
  map_add' v w := rfl
  map_smul' c v := rfl
  norm_map' v := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_comm

theorem swap_at (v : Pair n) (i j : n) : swap v i j = v j i := rfl

/-- What is done to the first body. -/
noncomputable def left (X : One n →L[ℂ] One n) : Pair n →L[ℂ] Pair n := ((swap (n := n)).toContinuousLinearEquiv : Pair n →L[ℂ] Pair n) * right X * ((swap (n := n)).toContinuousLinearEquiv : Pair n →L[ℂ] Pair n)

theorem left_at (X : One n →L[ℂ] One n) (v : Pair n) : left X v = swap (n := n) (right X (swap (n := n) v)) := rfl

theorem swap_twice (v : Pair n) : swap (n := n) (swap (n := n) v) = v := rfl

/-- The exchange can be moved to the other side. -/
theorem swap_side (v w : Pair n) : ⟪v, swap (n := n) w⟫_ℂ = ⟪swap (n := n) v, w⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map (swap (n := n)) (swap (n := n) v), swap_twice]

theorem inside_left : Inside (left (n := n)) where
  add A B := ContinuousLinearMap.ext fun v => by simp only [left_at, inside_right.add, ContinuousLinearMap.add_apply, map_add]
  smul c A := ContinuousLinearMap.ext fun v => by simp only [left_at, inside_right.smul, ContinuousLinearMap.smul_apply, map_smul]
  mul A B := ContinuousLinearMap.ext fun v => by simp only [left_at, inside_right.mul, ContinuousLinearMap.mul_apply, swap_twice]
  star A := ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
    rw [adjoint_inner_right, left_at, left_at, inside_right.star, swap_side, adjoint_inner_right, ← swap_side]
  one := ContinuousLinearMap.ext fun v => by rw [left_at, inside_right.one]; rfl
  small A := opNorm_le_bound _ (norm_nonneg A) fun v => by
    rw [left_at, LinearIsometryEquiv.norm_map]
    refine ((right A).le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (inside_right.small A) (norm_nonneg v)

variable [DecidableEq n]

/-- An operator on one body, written out in its levels. -/
theorem entries (X : One n →L[ℂ] One n) (v : One n) (j : n) : X v j = ∑ k, v k * X (EuclideanSpace.single k 1) j := by
  have k := congrArg (fun u => EuclideanSpace.proj (𝕜 := ℂ) (ι := n) j (X u)) ((EuclideanSpace.basisFun n ℂ).sum_repr v)
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply] at k
  exact k.symm

theorem left_entries (X : One n →L[ℂ] One n) (v : Pair n) (i j : n) : left X v i j = ∑ k, v k j * X (EuclideanSpace.single k 1) i := by
  rw [left_at, swap_at, right_at, entries]; rfl

/-- What is done to one body commutes with what is done to the other one. -/
theorem commute (X Y : One n →L[ℂ] One n) : left X * right Y = right Y * left X := ContinuousLinearMap.ext fun v => by
  ext i j
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, left_entries, right_at, entries Y (left X v i)]
  simp only [left_entries, right_at]
  simp only [entries Y (v _), Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The two places. -/
noncomputable def place : Bool → (One n →L[ℂ] One n) → (Pair n →L[ℂ] Pair n)
  | false => left
  | true => right

omit [DecidableEq n] in
theorem inside_place : ∀ b, Inside (place (n := n) b)
  | false => inside_left
  | true => inside_right

theorem place_apart : ∀ b b', b ≠ b' → ∀ X Y : One n →L[ℂ] One n, place b X * place b' Y = place b' Y * place b X
  | false, false, h => absurd rfl h
  | true, true, h => absurd rfl h
  | false, true, _ => commute
  | true, false, _ => fun X Y => (commute Y X).symm

end pair

section atoms

/-- The energy of an atom with two levels that are `ω` apart. -/
noncomputable def gap (ω : ℝ) : One Bool →L[ℂ] One Bool := (ω : ℂ) • step (EuclideanSpace.single true 1) (EuclideanSpace.single true 1)

/-- The full interaction of an atom with a wave: it changes the level, with the strength `b`. -/
noncomputable def turnover (b : ℝ) : One Bool →L[ℂ] One Bool := (b : ℂ) • (step (EuclideanSpace.single true 1) (EuclideanSpace.single false 1) + step (EuclideanSpace.single false 1) (EuclideanSpace.single true 1))

theorem gap_at (ω : ℝ) (c : Bool) : gap ω (EuclideanSpace.single c 1) = (if c then (ω : ℂ) else 0) • EuclideanSpace.single c 1 := by
  cases c <;> simp [gap, step_at, EuclideanSpace.inner_single_left]

theorem turnover_at (b : ℝ) (c : Bool) : turnover b (EuclideanSpace.single c 1) = (b : ℂ) • EuclideanSpace.single (!c) 1 := by
  cases c <;> simp [turnover, step_at, EuclideanSpace.inner_single_left]

theorem gap_sym (ω : ℝ) : adjoint (gap ω) = gap ω := by
  rw [gap, map_smulₛₗ, Complex.conj_ofReal, Ownsplit.step_star]

theorem turnover_sym (b : ℝ) : adjoint (turnover b) = turnover b := by
  rw [turnover, map_smulₛₗ, Complex.conj_ofReal, map_add, Ownsplit.step_star, Ownsplit.step_star, add_comm]

/-- **Any number of waves.** Take an atom with two levels that have different energies. The waves turn the levels into each other in any way (`cross`): each wave has its own strength and phase, and they can be different for going up and going down. So the waves can have any directions and polarizations, and the atom can be anywhere. Then light of any frequency that has a force on the atom leaves none of its states alone. -/
theorem atom_wakes {κ : Type*} {f : κ → ℝ} {s : Finset κ} {a : κ → One Bool →L[ℂ] One Bool} {ω : ℝ} (w0 : ω ≠ 0) (cross : ∀ k ∈ s, ∀ c, a k (EuclideanSpace.single c 1) c = 0) (v : ℝ) : Wakes (gap ω) a s f v := fun q one z e1 e2 e3 => by
  have wC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w0
  set F := force a s f v z with hF
  have diag : ∀ c, F (EuclideanSpace.single c 1) c = 0 := fun c => by
    have e : F (EuclideanSpace.single c 1) c = ∑ k ∈ s.filter (fun k => f k = v), z k * a k (EuclideanSpace.single c 1) c := by
      rw [hF, force, ContinuousLinearMap.sum_apply]
      exact (map_sum (EuclideanSpace.proj (𝕜 := ℂ) c) _ _).trans (Finset.sum_congr rfl fun k _ => rfl)
    rw [e]
    exact Finset.sum_eq_zero fun k hk => by rw [cross k (Finset.mem_filter.mp hk).1 c, mul_zero]
  -- a state with one energy is one of the two levels
  obtain ⟨c, qc, qn⟩ : ∃ c : Bool, q c ≠ 0 ∧ q (!c) = 0 := by
    obtain ⟨x, e1⟩ := e1
    have g : ∀ j, (if j then (ω : ℂ) else 0) * q j = x * q j := fun j => by
      have k := congrArg (fun u : One Bool => u j) e1
      have l : gap ω q j = (if j then (ω : ℂ) else 0) * q j := by
        rw [entries, Fintype.sum_bool, gap_at, gap_at]
        cases j <;> simp [mul_comm]
      rw [← l]; exact k
    have gt := g true
    have gf := g false
    simp only [if_true, Bool.false_eq_true, if_false, zero_mul] at gt gf
    by_cases t0 : q true = 0
    · refine ⟨false, fun f0 => ?_, t0⟩
      have : q = 0 := by ext j; cases j; exacts [f0, t0]
      rw [this, norm_zero] at one
      exact zero_ne_one one
    · have xw := mul_right_cancel₀ t0 gt
      exact ⟨true, t0, (mul_eq_zero.mp gf.symm).resolve_left (by rw [← xw]; exact wC)⟩
  -- what the force makes of this level
  have go : ∀ X : One Bool →L[ℂ] One Bool, (∃ y : ℂ, X q = y • q) → X (EuclideanSpace.single c 1) (!c) = 0 := fun X hX => by
    obtain ⟨y, hy⟩ := hX
    have k := congrArg (fun u : One Bool => u (!c)) hy
    have l : X q (!c) = q c * X (EuclideanSpace.single c 1) (!c) := by
      rw [entries, Fintype.sum_bool]
      cases c
      · rw [show q true = 0 from qn, zero_mul, zero_add]
      · rw [show q false = 0 from qn, zero_mul, add_zero]
    have m : (y • q) (!c) = 0 := by show y * q (!c) = 0; rw [qn, mul_zero]
    exact (mul_eq_zero.mp (l.symm.trans (k.trans m))).resolve_left qc
  have up := go F e2
  have down : F (EuclideanSpace.single (!c) 1) c = 0 := by
    have k := go (adjoint F) e3
    have a1 : adjoint F (EuclideanSpace.single c 1) (!c) = ⟪(EuclideanSpace.single (!c) 1 : One Bool), adjoint F (EuclideanSpace.single c 1)⟫_ℂ := by rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have a2 : ⟪F (EuclideanSpace.single (!c) 1), (EuclideanSpace.single c 1 : One Bool)⟫_ℂ = conj (F (EuclideanSpace.single (!c) 1) c) := by rw [EuclideanSpace.inner_single_right, one_mul]
    rw [a1, adjoint_inner_right, a2] at k
    exact (map_eq_zero _).mp k
  ext u j
  rw [entries, Fintype.sum_bool]
  show _ = (0 : ℂ)
  have dt := diag true
  have df := diag false
  cases c
  · have u1 : F (EuclideanSpace.single false 1) true = 0 := up
    have u2 : F (EuclideanSpace.single true 1) false = 0 := down
    cases j
    · rw [u2, df, mul_zero, mul_zero, add_zero]
    · rw [u1, dt, mul_zero, mul_zero, add_zero]
  · have u1 : F (EuclideanSpace.single true 1) false = 0 := up
    have u2 : F (EuclideanSpace.single false 1) true = 0 := down
    cases j
    · rw [u1, df, mul_zero, mul_zero, add_zero]
    · rw [u2, dt, mul_zero, mul_zero, add_zero]

theorem turnover_cross (b : ℝ) (c : Bool) : turnover b (EuclideanSpace.single c 1) c = 0 := by
  rw [turnover_at]
  cases c <;> simp

theorem turnover_zero {b : ℝ} (z : turnover b = 0) : b = 0 := by
  have k := congrArg (fun X : One Bool →L[ℂ] One Bool => X (EuclideanSpace.single true 1) false) z
  simpa [turnover_at] using k

/-- **No light leaves a state of a single atom alone**, if its levels have different energies and it acts on one wave with this frequency. -/
theorem atom_bright {κ : Type*} {f : κ → ℝ} {s : Finset κ} {a : κ → One Bool →L[ℂ] One Bool} {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) {ω b : ℝ} (w0 : ω ≠ 0) (b0 : b ≠ 0) (ai : a i = turnover b) : Bright (gap ω) a s f (f i) := by
  have wC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w0
  refine Everylevel.every_level (EuclideanSpace.basisFun Bool ℂ) (e := fun c => if c then (ω : ℂ) else 0) (fun c => ?_) (fun c d e => ?_) hi single fun c => ⟨!c, by cases c <;> simp, Or.inl ?_⟩
  · rw [EuclideanSpace.basisFun_apply, gap_at]
  · cases c <;> cases d <;> first | rfl | exact absurd (by simpa using e) w0 | exact absurd (by simpa using e.symm) w0
  · rw [ai, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply, turnover_at, inner_smul_right, EuclideanSpace.inner_single_left]
    simpa using b0

/-- The state of the pair that changes its sign if the atoms are exchanged. -/
noncomputable def odd : Pair Bool := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => if i = j then 0 else if i then (((√2)⁻¹ : ℝ) : ℂ) else -(((√2)⁻¹ : ℝ) : ℂ)

theorem odd_at (i j : Bool) : odd i j = if i = j then 0 else if i then (((√2)⁻¹ : ℝ) : ℂ) else -(((√2)⁻¹ : ℝ) : ℂ) := rfl

theorem odd_one : ‖odd‖ = 1 := by
  refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, odd_at]
  have h : ((√2)⁻¹) ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt zero_le_two]
  simp only [Bool.true_eq_false, Bool.false_eq_true, if_true, if_false, norm_zero, Complex.norm_real, norm_neg, Real.norm_eq_abs, sq_abs, h]
  norm_num

/-- **Whatever acts on both atoms in the same way leaves this state alone.** -/
theorem odd_rests (X : One Bool →L[ℂ] One Bool) : (left X + right X) odd = (X (EuclideanSpace.single true 1) true + X (EuclideanSpace.single false 1) false) • odd := by
  ext i j
  rw [ContinuousLinearMap.add_apply]
  show left X odd i j + right X odd i j = _ * odd i j
  rw [left_entries, right_at, entries X (odd i)]
  cases i <;> cases j <;> simp [odd_at] <;> ring

/-- **So the pair of two equal atoms is left alone by common light**, although neither of the atoms is. -/
theorem pair_not_bright {κ : Type*} {f : κ → ℝ} {s : Finset κ} {i : κ} (hi : i ∈ s) (h : One Bool →L[ℂ] One Bool) (a : κ → One Bool →L[ℂ] One Bool) : ¬ Bright (left h + right h) (fun k => left (a k) + right (a k)) s f (f i) := fun br => by
  have F : force (fun k => left (a k) + right (a k)) s f (f i) (fun _ => 1) = left (∑ k ∈ s.filter (fun k => f k = f i), a k) + right (∑ k ∈ s.filter (fun k => f k = f i), a k) := by
    rw [force, Ownsplit.sum_inside inside_left, Ownsplit.sum_inside inside_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => one_smul ℂ _
  refine one_ne_zero (br odd odd_one (fun _ => 1) ⟨_, odd_rests h⟩ ⟨_, by rw [F]; exact odd_rests _⟩ ⟨_, by rw [F, map_add, ← inside_left.star, ← inside_right.star]; exact odd_rests _⟩ i hi rfl)

/-- The same for the weaker condition `Anylight.Wakes`: common light that acts on each of two equal atoms leaves the state `odd` of the pair alone. -/
theorem pair_sleeps {κ : Type*} [DecidableEq κ] {f : κ → ℝ} {s : Finset κ} {i : κ} (hi : i ∈ s) (h : One Bool →L[ℂ] One Bool) {a : κ → One Bool →L[ℂ] One Bool} {c d : Bool} (acts : a i (EuclideanSpace.single c 1) d ≠ 0) (ne : d ≠ c) : ¬ Wakes (left h + right h) (fun k => left (a k) + right (a k)) s f (f i) := fun wa => by
  have F : force (fun k => left (a k) + right (a k)) s f (f i) (fun k => if k = i then 1 else 0) = left (a i) + right (a i) := by
    have mem : i ∈ s.filter fun k => f k = f i := Finset.mem_filter.mpr ⟨hi, rfl⟩
    have rest : ∀ k ∈ s.filter (fun k => f k = f i), k ≠ i → (if k = i then (1 : ℂ) else 0) • (left (a k) + right (a k)) = 0 := fun k _ hk => by rw [if_neg hk]; exact zero_smul ℂ (left (a k) + right (a k))
    rw [force, Finset.sum_eq_single_of_mem i mem rest, if_pos rfl, one_smul]
  have z := wa odd odd_one (fun k => if k = i then 1 else 0) ⟨_, odd_rests h⟩ ⟨_, by rw [F]; exact odd_rests _⟩ ⟨_, by rw [F, map_add, ← inside_left.star, ← inside_right.star]; exact odd_rests _⟩
  rw [F] at z
  -- the state in which both atoms are in the level `c`
  have k := congrArg (fun X : Pair Bool →L[ℂ] Pair Bool => X (WithLp.toLp 2 fun x => if x = c then EuclideanSpace.single c 1 else 0) c d) z
  refine acts (Eq.trans ?_ k)
  show _ = left (a i) _ c d + right (a i) _ c d
  rw [left_entries, right_at]
  have none : ∀ x : Bool, (WithLp.toLp 2 (fun x => if x = c then EuclideanSpace.single c 1 else 0) : Pair Bool) x d = 0 := fun x => by
    show (if x = c then EuclideanSpace.single c 1 else 0 : One Bool) d = 0
    split_ifs
    · simp [ne]
    · rfl
  have same : (WithLp.toLp 2 (fun x => if x = c then EuclideanSpace.single c 1 else 0) : Pair Bool) c = EuclideanSpace.single c 1 := if_pos rfl
  rw [Finset.sum_eq_zero fun x _ => by rw [none x, zero_mul], zero_add, same]

/-- **If each atom has a state of its own, the pair is at most half in the state `odd`.** So the state `odd` is not a mixture of such states. Histories in which each atom has a state of its own cannot show everything that this pair shows. -/
theorem half_odd {x : Pair Bool} {p q : One Bool} (p1 : ‖p‖ = 1) (q1 : ‖q‖ = 1) (own : left (step p p) x = x) (own' : right (step q q) x = x) : ‖⟪odd, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 / 2 := by
  -- the state is a product
  obtain ⟨d, hd⟩ : ∃ d : ℂ, ∀ i j, x i j = d * (p i * q j) := by
    have r : ∀ i j, x i j = ⟪q, x i⟫_ℂ * q j := fun i j => by
      conv_lhs => rw [← own', right_at, step_at]
      rfl
    refine ⟨⟪p, WithLp.toLp 2 fun k => ⟪q, x k⟫_ℂ⟫_ℂ, fun i j => ?_⟩
    have l : x i j = ⟪p, swap x j⟫_ℂ * p i := by
      conv_lhs => rw [← own, left_at, swap_at, right_at, step_at]
      rfl
    have m : swap x j = q j • (WithLp.toLp 2 fun k => ⟪q, x k⟫_ℂ : One Bool) := by
      ext k
      rw [swap_at, r]
      exact mul_comm _ _
    rw [l, m, inner_smul_right]
    ring
  have np := EuclideanSpace.norm_sq_eq p
  have nq := EuclideanSpace.norm_sq_eq q
  rw [p1, one_pow, Fintype.sum_bool] at np
  rw [q1, one_pow, Fintype.sum_bool] at nq
  have nx : ‖x‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [EuclideanSpace.norm_sq_eq, hd, Fintype.sum_bool, norm_mul, mul_pow]
    linear_combination (-‖d‖ ^ 2 * (‖q true‖ ^ 2 + ‖q false‖ ^ 2)) * np - ‖d‖ ^ 2 * nq
  have h2 : ((√2)⁻¹) ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt zero_le_two]
  have e : ⟪odd, x⟫_ℂ = (((√2)⁻¹ : ℝ) : ℂ) * (d * (p true * q false - p false * q true)) := by
    rw [PiLp.inner_apply, Fintype.sum_bool, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_bool, Fintype.sum_bool]
    simp only [odd_at, hd]
    simp
    ring
  have cs : ‖p true * q false - p false * q true‖ ^ 2 ≤ 1 := by
    have t := norm_sub_le (p true * q false) (p false * q true)
    rw [norm_mul, norm_mul] at t
    refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
    nlinarith [sq_nonneg (‖p true‖ * ‖q true‖ - ‖p false‖ * ‖q false‖)]
  rw [e, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, h2, nx]
  nlinarith [mul_le_mul_of_nonneg_left cs (sq_nonneg ‖d‖)]

/-- **Two atoms in the same light.** Take two atoms with two levels each, which are `ω b` apart. Each of the waves turns the levels of each atom into each other in any way. There are laws for the atoms as in `Askeach.Bodies`, and light that acts on one of them leaves none of its states alone, whether the atoms are equal or not. So `Commontime.one_time` holds for both of them, with any number of waves. -/
theorem two_atoms {κ : Type*} {f : κ → ℝ} {s : Finset κ} {ω : Bool → ℝ} {a : Bool → κ → One Bool →L[ℂ] One Bool} (w0 : ∀ b, ω b ≠ 0) (cross : ∀ b, ∀ k ∈ s, ∀ c, a b k (EuclideanSpace.single c 1) c = 0) :
    (∃ (P : ∀ _ : Bool, ℝ → One Bool ≃ₗᵢ[ℂ] One Bool) (R : ℝ → Pair Bool ≃ₗᵢ[ℂ] Pair Bool), Bodies (place (n := Bool)) P (fun b => gap (ω b)) a R (fun k => ∑ b, place b (a b k)) s) ∧
      ∀ b v, Wakes (gap (ω b)) (a b) s f v :=
  ⟨bodies_there inside_place place_apart (fun b => gap_sym (ω b)) _ s, fun b v => atom_wakes (w0 b) (cross b) v⟩

end atoms

#print axioms only_own
#print axioms law_there
#print axioms law_back
#print axioms bodies_there
#print axioms right_at
#print axioms inside_right
#print axioms swap_at
#print axioms left_at
#print axioms swap_twice
#print axioms swap_side
#print axioms inside_left
#print axioms entries
#print axioms left_entries
#print axioms commute
#print axioms inside_place
#print axioms place_apart
#print axioms gap_at
#print axioms turnover_at
#print axioms gap_sym
#print axioms turnover_sym
#print axioms atom_wakes
#print axioms turnover_cross
#print axioms turnover_zero
#print axioms atom_bright
#print axioms odd_at
#print axioms odd_one
#print axioms odd_rests
#print axioms pair_not_bright
#print axioms pair_sleeps
#print axioms half_odd
#print axioms two_atoms
end Twobodies
