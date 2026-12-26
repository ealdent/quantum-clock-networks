import Motion

/- Which constraints can be kept in every spacetime. All ten leave no room for
   curvature. The six idle ones always agree with each other. This file finds
   the interacting constraints that can be added to them. -/
namespace One
open Finset Matrix Table Bend Curve Model Exchange Four Timeless
open Light hiding ray

variable {B : Type*} [CommRing B] [Algebra ℂ B]

abbrev Pair := Fin 2 ⊕ Fin 2

/-! ## Matrices of numbers acting on amplitudes -/

theorem act_add (M N : Matrix Pair Pair ℂ) (ψ : Pair → B) (s : Pair) : act (M + N) ψ s = act M ψ s + act N ψ s := by
  simp only [act, Matrix.add_apply, map_add, add_mul, sum_add_distrib]
theorem act_smul (c : ℂ) (M : Matrix Pair Pair ℂ) (ψ : Pair → B) (s : Pair) : act (c • M) ψ s = algebraMap ℂ B c * act M ψ s := by
  simp only [act, Matrix.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]
theorem act_plus (M : Matrix Pair Pair ℂ) (ψ φ : Pair → B) (s : Pair) :
    act M (fun u => ψ u + φ u) s = act M ψ s + act M φ s := by
  simp only [act, mul_add, sum_add_distrib]
theorem act_minus (M : Matrix Pair Pair ℂ) (ψ φ : Pair → B) (s : Pair) :
    act M (fun u => ψ u - φ u) s = act M ψ s - act M φ s := by
  simp only [act, mul_sub, sum_sub_distrib]
theorem act_scale (M : Matrix Pair Pair ℂ) (c : B) (ψ : Pair → B) (s : Pair) :
    act M (fun u => c * ψ u) s = c * act M ψ s := by
  simp only [act, mul_sum]; exact sum_congr rfl fun u _ => by ring
theorem act_sum {κ : Type*} (t : Finset κ) (M : Matrix Pair Pair ℂ) (ψ : κ → Pair → B) (s : Pair) :
    act M (fun u => ∑ k ∈ t, ψ k u) s = ∑ k ∈ t, act M (ψ k) s := by
  simp only [act, mul_sum]; exact sum_comm
theorem act_act (M N : Matrix Pair Pair ℂ) (ψ : Pair → B) (s : Pair) : act M (act N ψ) s = act (M * N) ψ s := by
  simp only [act, Matrix.mul_apply, map_sum, map_mul, mul_sum, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
theorem der_act (D : Derivation ℂ B B) (M : Matrix Pair Pair ℂ) (ψ : Pair → B) (s : Pair) :
    D (act M ψ s) = act M (fun u => D (ψ u)) s := by
  simp only [act, map_sum]
  exact sum_congr rfl fun u _ => by rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

/-! ## One more constraint -/

/-- What an idle constraint does to the pair. -/
noncomputable def E (h : Skew 3) : Matrix Pair Pair ℂ := fromBlocks (gen h) 0 0 (-(gen h)ᴴ)

theorem E_exchange (Λ : ℝ) (h : Skew 3) : exchange Λ (0, h) = E h := by
  rw [exchange_apply, map_zero, map_zero, smul_zero]; rfl

variable {p : Fin 4 → Derivation ℂ B B} {l : Fin 4 → Fin 4 → Derivation ℂ B B}

/-- An idle constraint, applied to any amplitudes. -/
noncomputable def idle (l : Fin 4 → Fin 4 → Derivation ℂ B B) (i j : Fin 4) (ψ : Pair → B) (s : Pair) : B :=
  l i j (ψ s) + act (E (spin i j)) ψ s

/-- A constraint that uses the four shifts of the clocks together. The
    matrices M say what happens to the pair with each shift, and N what
    happens to it without. There is one equation for each amplitude. -/
noncomputable def wave (p : Fin 4 → Derivation ℂ B B) (M : (Fin 4 → ℝ) →ₗ[ℝ] Matrix Pair Pair ℂ) (N : Matrix Pair Pair ℂ)
    (ψ : Pair → B) (s : Pair) : B :=
  ∑ k, sg B signs k * act (M (Pi.single k 1)) (fun u => p k (ψ u)) s - act N ψ s

theorem spin_single (i j k : Fin 4) : (spin i j).1 (Pi.single k 1) =
    d (Light.sign 3) j k • (Pi.single i 1 : Fin 4 → ℝ) + (-d (Light.sign 3) i k) • (Pi.single j 1 : Fin 4 → ℝ) := by
  funext r
  show Table.turn _ i j _ r = _
  simp only [Table.turn, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, δ]; ring

variable {M : (Fin 4 → ℝ) →ₗ[ℝ] Matrix Pair Pair ℂ} {N : Matrix Pair Pair ℂ}

theorem signs_unit (i : Fin 4) : signs i * signs i = 1 := by
  unfold signs
  rw [← Complex.ofReal_mul, sign_unit, Complex.ofReal_one]
theorem sg_unit (k : Fin 4) : sg B signs k * sg B signs k = 1 := by unfold sg; rw [← map_mul, signs_unit, map_one]
theorem d_signs (j k : Fin 4) : algebraMap ℂ B (d signs j k) = if k = j then sg B signs k else 0 := by
  unfold d δ sg
  by_cases h : k = j
  · rw [if_pos h, if_pos h.symm, mul_one, h]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero, map_zero]
theorem act_real (c : ℝ) (M : Matrix Pair Pair ℂ) (ψ : Pair → B) (s : Pair) :
    act (c • M) ψ s = algebraMap ℂ B c * act M ψ s := by rw [← act_smul]; rfl

/-- How far the new constraint is from commuting with an idle one. The
    curvature does not appear. -/
theorem differ (turn : ∀ i j k, com (l i j) (p k) = d signs j k • p i - d signs i k • p j) (i j : Fin 4)
    (ψ : Pair → B) (s : Pair) : idle l i j (wave p M N ψ) s - wave p M N (idle l i j ψ) s =
      ∑ k, sg B signs k * act (E (spin i j) * M (Pi.single k 1) - M (Pi.single k 1) * E (spin i j) -
        M ((spin i j).1 (Pi.single k 1))) (fun u => p k (ψ u)) s -
          act (E (spin i j) * N - N * E (spin i j)) ψ s := by
  have sub : ∀ (X Y : Matrix Pair Pair ℂ) (φ : Pair → B), act (X - Y) φ s = act X φ s - act Y φ s := fun X Y φ => by
    have h := act_add (X - Y) Y φ s
    rw [sub_add_cancel] at h
    rw [h]; ring
  have still : ∀ (D : Derivation ℂ B B) k, D (sg B signs k) = 0 := fun D k => D.map_algebraMap _
  have t : ∀ k b, l i j (p k b) = p k (l i j b) + (algebraMap ℂ B (d signs j k) * p i b - algebraMap ℂ B (d signs i k) * p j b) :=
    fun k b => by
      have := DFunLike.congr_fun (turn i j k) b
      simp only [com_apply, Derivation.sub_apply, Derivation.smul_apply, Algebra.smul_def] at this
      linear_combination this
  -- the idle constraint after the new one
  have one : idle l i j (wave p M N ψ) s = ∑ k, sg B signs k * act (M (Pi.single k 1)) (fun u => l i j (p k (ψ u))) s -
      act N (fun u => l i j (ψ u)) s + (∑ k, sg B signs k * act (E (spin i j) * M (Pi.single k 1)) (fun u => p k (ψ u)) s -
        act (E (spin i j) * N) ψ s) := by
    unfold idle wave
    rw [map_sub, map_sum, der_act, act_minus, act_sum, act_act]
    congr 1
    · congr 1
      exact sum_congr rfl fun k _ => by rw [Derivation.leibniz, still, smul_zero, add_zero, smul_eq_mul, der_act]
    · congr 1
      exact sum_congr rfl fun k _ => by rw [act_scale, act_act]
  -- the new one after the idle constraint
  have two : wave p M N (idle l i j ψ) s = ∑ k, sg B signs k * (act (M (Pi.single k 1)) (fun u => p k (l i j (ψ u))) s +
      act (M (Pi.single k 1) * E (spin i j)) (fun u => p k (ψ u)) s) -
        (act N (fun u => l i j (ψ u)) s + act (N * E (spin i j)) ψ s) := by
    unfold idle wave
    rw [act_plus, act_act]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← act_act, ← act_plus]
    congr 2
    funext u
    rw [map_add, der_act]
  have three : ∑ k, sg B signs k * act (M (Pi.single k 1)) (fun u => l i j (p k (ψ u))) s =
      ∑ k, sg B signs k * act (M (Pi.single k 1)) (fun u => p k (l i j (ψ u))) s +
        (act (M (Pi.single j 1)) (fun u => p i (ψ u)) s - act (M (Pi.single i 1)) (fun u => p j (ψ u)) s) := by
    simp only [t, act_plus, act_minus, act_scale, d_signs, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    congr 2
    · rw [sum_eq_single j (fun k _ h => by rw [if_neg h]; ring) (by simp), if_pos rfl]
      linear_combination act (M (Pi.single j 1)) (fun u => p i (ψ u)) s * sg_unit (B := B) j
    · rw [sum_eq_single i (fun k _ h => by rw [if_neg h]; ring) (by simp), if_pos rfl]
      linear_combination act (M (Pi.single i 1)) (fun u => p j (ψ u)) s * sg_unit (B := B) i
  have four : ∑ k, sg B signs k * act (M ((spin i j).1 (Pi.single k 1))) (fun u => p k (ψ u)) s =
      act (M (Pi.single i 1)) (fun u => p j (ψ u)) s - act (M (Pi.single j 1)) (fun u => p i (ψ u)) s := by
    have dd : ∀ a b, algebraMap ℂ B ((d (Light.sign 3) a b : ℝ) : ℂ) = algebraMap ℂ B (d signs a b) := fun a b => by
      congr 1; unfold d δ signs; split_ifs <;> simp
    simp only [spin_single, map_add, map_smul, act_add, act_real, Complex.ofReal_neg, map_neg, dd, d_signs, mul_add,
      sum_add_distrib]
    rw [sum_eq_single j (fun k _ h => by rw [if_neg h]; ring) (by simp), if_pos rfl,
      sum_eq_single i (fun k _ h => by rw [if_neg h]; ring) (by simp), if_pos rfl]
    linear_combination act (M (Pi.single i 1)) (fun u => p j (ψ u)) s * sg_unit (B := B) j -
      act (M (Pi.single j 1)) (fun u => p i (ψ u)) s * sg_unit (B := B) i
  rw [one, two, three]
  simp only [sub, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [four]; ring

/-- The new constraint commutes with the idle ones exactly if its matrices
    turn with the directions. This holds for every curvature. -/
theorem closes_iff (R : Readings signs p l) : (∀ i j (ψ : Pair → B) s, idle l i j (wave p M N ψ) s = wave p M N (idle l i j ψ) s) ↔
    ∀ i j, (∀ k u v, algebraMap ℂ B ((E (spin i j) * M (Pi.single k 1) - M (Pi.single k 1) * E (spin i j) -
      M ((spin i j).1 (Pi.single k 1))) u v) = 0) ∧ ∀ u v, algebraMap ℂ B ((E (spin i j) * N - N * E (spin i j)) u v) = 0 := by
  constructor
  · intro h i j
    have key : ∀ (b : B) u v, ∑ k, sg B signs k * (algebraMap ℂ B ((E (spin i j) * M (Pi.single k 1) -
        M (Pi.single k 1) * E (spin i j) - M ((spin i j).1 (Pi.single k 1))) u v) * p k b) -
          algebraMap ℂ B ((E (spin i j) * N - N * E (spin i j)) u v) * b = 0 := fun b u v => by
      have := differ (M := M) (N := N) R.turn i j (fun w => if w = v then b else 0) u
      rw [h, sub_self] at this
      rw [this]
      have pick : ∀ (X : Matrix Pair Pair ℂ) (f : Pair → B), (∀ w, w ≠ v → f w = 0) → act X f u = algebraMap ℂ B (X u v) * f v :=
        fun X f hf => sum_eq_single v (fun w _ hw => by rw [hf w hw, mul_zero]) (by simp)
      congr 1
      · refine sum_congr rfl fun k _ => ?_
        rw [pick _ _ fun w hw => by rw [if_neg hw, map_zero], if_pos rfl]
      · rw [pick _ _ fun w hw => by rw [if_neg hw], if_pos rfl]
    have hN : ∀ u v, algebraMap ℂ B ((E (spin i j) * N - N * E (spin i j)) u v) = 0 := fun u v => by
      have := key 1 u v
      simp only [Derivation.map_one_eq_zero, mul_zero, sum_const_zero, zero_sub, mul_one] at this
      exact neg_eq_zero.mp this
    refine ⟨fun k u v => ?_, hN⟩
    have f := (R.free (fun k => sg B signs k * algebraMap ℂ B ((E (spin i j) * M (Pi.single k 1) -
        M (Pi.single k 1) * E (spin i j) - M ((spin i j).1 (Pi.single k 1))) u v)) 0 (fun _ _ => by simp) (by
      refine Derivation.ext fun b => ?_
      rw [Derivation.add_apply, Bend.sum_apply', mix_apply]
      have := key b u v
      rw [hN, zero_mul, sub_zero] at this
      simp only [mul_assoc, this, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, add_zero, Derivation.zero_apply])).1 k
    linear_combination (sg B signs k) * f - algebraMap ℂ B ((E (spin i j) * M (Pi.single k 1) -
        M (Pi.single k 1) * E (spin i j) - M ((spin i j).1 (Pi.single k 1))) u v) * sg_unit (B := B) k
  · intro h i j ψ s
    rw [← sub_eq_zero, differ R.turn]
    have e1 : ∀ k, act (E (spin i j) * M (Pi.single k 1) - M (Pi.single k 1) * E (spin i j) -
        M ((spin i j).1 (Pi.single k 1))) (fun u => p k (ψ u)) s = 0 := fun k =>
      sum_eq_zero fun u _ => by rw [(h i j).1, zero_mul]
    have e2 : act (E (spin i j) * N - N * E (spin i j)) ψ s = 0 := sum_eq_zero fun u _ => by rw [(h i j).2, zero_mul]
    simp only [e1, e2, mul_zero, sum_const_zero, sub_zero]

/-! ## All constraints of this kind -/

/-- The two-by-two matrices of the six idle constraints. -/
theorem gen_all (a b : Fin 2) :
    (gen (spin 0 1) a b = !![0, -1 / 2; -1 / 2, 0] a b ∧ gen (spin 0 2) a b = !![0, Complex.I / 2; -Complex.I / 2, 0] a b ∧
      gen (spin 0 3) a b = !![-1 / 2, 0; 0, 1 / 2] a b) ∧
    (gen (spin 1 2) a b = !![-Complex.I / 2, 0; 0, Complex.I / 2] a b ∧ gen (spin 1 3) a b = !![0, 1 / 2; -1 / 2, 0] a b ∧
      gen (spin 2 3) a b = !![0, -Complex.I / 2; -Complex.I / 2, 0] a b) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rw [Motion.gen_spin (by decide)] <;> fin_cases a <;> fin_cases b <;>
    simp [Motion.tab] <;> ring

/-- The first and second part turn alike, and change velocity oppositely. -/
theorem sides (a : Fin 4) (ha : a = 1 ∨ a = 2 ∨ a = 3) : (gen (spin 0 a))ᴴ = gen (spin 0 a) ∧
    pauli (Pi.single a 1) = (-2 : ℂ) • gen (spin 0 a) ∧ rev (Pi.single a 1) = (2 : ℂ) • gen (spin 0 a) := by
  rw [pauli_her]
  rcases ha with h | h | h <;> subst h <;> refine ⟨?_, ?_, ?_⟩ <;> ext x y <;>
    simp only [conjTranspose_apply, Matrix.smul_apply, (gen_all _ _).1.1, (gen_all _ _).1.2.1, (gen_all _ _).1.2.2, smul_eq_mul] <;>
    fin_cases x <;> fin_cases y <;> apply Complex.ext <;> simp [her, rev, ver] <;> norm_num
theorem rotations : (gen (spin 1 2))ᴴ = -gen (spin 1 2) ∧ (gen (spin 1 3))ᴴ = -gen (spin 1 3) := by
  refine ⟨?_, ?_⟩ <;> ext x y <;>
    simp only [conjTranspose_apply, Matrix.neg_apply, (gen_all _ _).2.1, (gen_all _ _).2.2.1] <;>
    fin_cases x <;> fin_cases y <;> apply Complex.ext <;> simp <;> norm_num
theorem at_rest : pauli (Pi.single 0 1) = 1 ∧ rev (Pi.single 0 1) = 1 := by
  rw [pauli_her]
  refine ⟨?_, ?_⟩ <;> ext x y <;> fin_cases x <;> fin_cases y <;> apply Complex.ext <;> simp [her, rev, ver]

/-- A matrix that does not notice rotations is a number. -/
theorem number {A : Matrix (Fin 2) (Fin 2) ℂ} (h1 : gen (spin 1 2) * A = A * gen (spin 1 2))
    (h2 : gen (spin 1 3) * A = A * gen (spin 1 3)) : A = A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have a := congrFun (congrFun h1 0) 1
  have b := congrFun (congrFun h1 1) 0
  have c := congrFun (congrFun h2 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, (gen_all _ _).2.1, (gen_all _ _).2.2.1] at a b c
  simp at a b c
  have I2 := Complex.I_mul_I
  have a' : A 0 1 = 0 := by linear_combination Complex.I * a + A 0 1 * I2
  have b' : A 1 0 = 0 := by linear_combination -Complex.I * b + A 1 0 * I2
  have c' : A 1 1 = A 0 0 := by linear_combination 2 * c
  ext x y; fin_cases x <;> fin_cases y <;> simp [a', b', c']

theorem spin_rest (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) : (spin i j).1 (Pi.single 0 1) = 0 := by
  rw [spin_single, d_ne hi, d_ne hj]; simp
theorem spin_boost (a : Fin 4) (ha : a ≠ 0) : (spin 0 a).1 (Pi.single 0 1) = -(Pi.single a 1 : Fin 4 → ℝ) := by
  rw [spin_single, d_ne ha, d_self, show Light.sign 3 0 = 1 from rfl]; simp

theorem axes (v : Fin 4 → ℝ) : v = v 0 • (Pi.single 0 1 : Fin 4 → ℝ) + v 1 • (Pi.single 1 1 : Fin 4 → ℝ) +
    v 2 • (Pi.single 2 1 : Fin 4 → ℝ) + v 3 • (Pi.single 3 1 : Fin 4 → ℝ) := by
  funext i; fin_cases i <;> simp

/-- **There is one constraint of this kind.** Its matrices turn with the
    directions only if a shift along v moves the excitation between the parts
    with the matrix of the direction v. What is left to choose are four
    numbers. -/
theorem only (hM : ∀ i j k, E (spin i j) * M (Pi.single k 1) - M (Pi.single k 1) * E (spin i j) = M ((spin i j).1 (Pi.single k 1)))
    (hN : ∀ i j, E (spin i j) * N = N * E (spin i j)) : ∃ c1 c2 a b : ℂ,
      (∀ v, M v = fromBlocks 0 (c1 • pauli v) (c2 • rev v) 0) ∧ N = fromBlocks (a • 1) 0 0 (b • 1) := by
  -- the four blocks of a matrix that turns with the directions
  have cut : ∀ (h : Skew 3) (X : Matrix Pair Pair ℂ), E h * X - X * E h = fromBlocks
      (gen h * X.toBlocks₁₁ - X.toBlocks₁₁ * gen h) (gen h * X.toBlocks₁₂ + X.toBlocks₁₂ * (gen h)ᴴ)
      (-((gen h)ᴴ * X.toBlocks₂₁) - X.toBlocks₂₁ * gen h) (-((gen h)ᴴ * X.toBlocks₂₂) + X.toBlocks₂₂ * (gen h)ᴴ) := fun h X => by
    conv_lhs => rw [← fromBlocks_toBlocks X]
    rw [E, fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1 <;> simp [sub_eq_add_neg]
  -- the four blocks of a matrix that does not notice rotations are numbers
  have still : ∀ X : Matrix Pair Pair ℂ, E (spin 1 2) * X - X * E (spin 1 2) = 0 → E (spin 1 3) * X - X * E (spin 1 3) = 0 →
      ∃ a b c d : ℂ, X = fromBlocks (a • 1) (b • 1) (c • 1) (d • 1) := fun X h1 h2 => by
    rw [cut, ← fromBlocks_zero, fromBlocks_inj, rotations.1] at h1
    rw [cut, ← fromBlocks_zero, fromBlocks_inj, rotations.2] at h2
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← sub_eq_add_neg, sub_eq_zero] at h1 h2
    refine ⟨X.toBlocks₁₁ 0 0, X.toBlocks₁₂ 0 0, X.toBlocks₂₁ 0 0, X.toBlocks₂₂ 0 0, (fromBlocks_toBlocks X).symm.trans ?_⟩
    rw [← number h1.1 h2.1, ← number h1.2.1 h2.2.1, ← number h1.2.2.1 h2.2.2.1]
    congr 1
    exact number h1.2.2.2 h2.2.2.2
  have rest : ∀ i j, i ≠ 0 → j ≠ 0 → E (spin i j) * M (Pi.single 0 1) - M (Pi.single 0 1) * E (spin i j) = 0 :=
    fun i j hi hj => by rw [hM, spin_rest i j hi hj, map_zero]
  obtain ⟨a, b, c, e, h0⟩ := still _ (rest 1 2 (by decide) (by decide)) (rest 1 3 (by decide) (by decide))
  -- a change of velocity gives the other three directions
  have go : ∀ k : Fin 4, k = 1 ∨ k = 2 ∨ k = 3 → M (Pi.single k 1) = fromBlocks 0 (b • pauli (Pi.single k 1)) (c • rev (Pi.single k 1)) 0 :=
    fun k hk => by
      have ne : k ≠ 0 := by rcases hk with h | h | h <;> subst h <;> decide
      obtain ⟨s1, s2, s3⟩ := sides k hk
      have h := hM 0 k 0
      rw [cut, spin_boost k ne, map_neg, h0] at h
      rw [← neg_eq_iff_eq_neg.mpr h, fromBlocks_neg, s2, s3]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, s1]
      congr 1 <;> simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] <;> module
  -- and back
  have back := hM 0 1 1
  rw [cut, go 1 (Or.inl rfl), spin_single, d_self, d_ne (by decide), show Light.sign 3 1 = -1 from rfl, neg_zero, zero_smul,
    add_zero, map_smul, h0] at back
  have a0 : a = 0 := by
    have := congrFun (congrFun (congrArg toBlocks₁₁ back) 0) 0
    simpa [fromBlocks_neg] using this
  have e0 : e = 0 := by
    have := congrFun (congrFun (congrArg toBlocks₂₂ back) 0) 0
    simpa [fromBlocks_neg] using this
  -- the part without shifts
  obtain ⟨a', b', c', e', n0⟩ := still N (sub_eq_zero.mpr (hN 1 2)) (sub_eq_zero.mpr (hN 1 3))
  have n := sub_eq_zero.mpr (hN 0 3)
  rw [cut, n0, (sides 3 (by decide)).1] at n
  have g : gen (spin 0 3) 0 0 = -1 / 2 := by rw [(gen_all 0 0).1.2.2]; rfl
  have b0 : b' = 0 := by
    have := congrFun (congrFun (congrArg toBlocks₁₂ n) 0) 0
    simp only [toBlocks_fromBlocks₁₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply,
      Matrix.smul_apply, g, smul_eq_mul] at this
    exact neg_eq_zero.mp ((by ring : -b' = b' * (-1 / 2) + b' * (-1 / 2)).trans this)
  have c0 : c' = 0 := by
    have := congrFun (congrFun (congrArg toBlocks₂₁ n) 0) 0
    simp only [toBlocks_fromBlocks₂₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, g, smul_eq_mul] at this
    exact (by ring : c' = -(c' * (-1 / 2)) - c' * (-1 / 2)).trans this
  refine ⟨b, c, a', e', fun v => ?_, by rw [n0, b0, c0, zero_smul]⟩
  have h0' : M (Pi.single 0 1) = fromBlocks 0 (b • pauli (Pi.single 0 1)) (c • rev (Pi.single 0 1)) 0 := by
    rw [h0, a0, e0, at_rest.1, at_rest.2, zero_smul]
  rw [axes v]
  simp only [map_add, map_smul, h0', go 1 (by decide), go 2 (by decide), go 3 (by decide), fromBlocks_smul, fromBlocks_add,
    smul_zero, add_zero, smul_add]
  congr 1 <;> simp only [smul_comm (_ : ℝ) (_ : ℂ)]

/-- **One constraint can be added in every spacetime.** A constraint that has
    one equation for each amplitude and uses the shifts of the clocks agrees
    with the six idle ones exactly if it is of this form, for any curvature.
    It is Dirac's equation. -/
theorem single [Nontrivial B] (R : Readings signs p l) :
    (∀ i j (ψ : Pair → B) s, idle l i j (wave p M N ψ) s = wave p M N (idle l i j ψ) s) ↔
      ∃ c1 c2 a b : ℂ, (∀ v, M v = fromBlocks 0 (c1 • pauli v) (c2 • rev v) 0) ∧ N = fromBlocks (a • 1) 0 0 (b • 1) := by
  have inj : ∀ c, algebraMap ℂ B c = 0 → c = 0 := fun c h => (map_eq_zero_iff _ (algebraMap ℂ B).injective).mp h
  rw [closes_iff R]
  constructor
  · intro h
    refine only (fun i j k => sub_eq_zero.mp (Matrix.ext fun u v => inj _ ((h i j).1 k u v))) fun i j =>
      sub_eq_zero.mp (Matrix.ext fun u v => inj _ ((h i j).2 u v))
  · rintro ⟨c1, c2, a, b, hM, hN⟩ i j
    have e1 : ∀ v, E (spin i j) * M v - M v * E (spin i j) - M ((spin i j).1 v) = 0 := fun v => by
      rw [hM, hM, ← gen_pauli, ← neg_eq_iff_eq_neg.mpr (gen_rev (spin i j) v), E, fromBlocks_multiply, fromBlocks_multiply,
        sub_eq_add_neg, sub_eq_add_neg, fromBlocks_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_add, ← fromBlocks_zero]
      congr 1 <;> simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg,
        smul_add, smul_neg, add_zero, zero_add, neg_zero, neg_neg] <;> first | abel1 | simp
    have e2 : E (spin i j) * N - N * E (spin i j) = 0 := by
      rw [hN, E, fromBlocks_multiply, fromBlocks_multiply, sub_eq_zero]
      congr 1 <;> simp
    exact ⟨fun k u v => by rw [e1, Matrix.zero_apply, map_zero], fun u v => by rw [e2, Matrix.zero_apply, map_zero]⟩

/-- The matrices of this constraint. -/
noncomputable def D : (Fin 4 → ℝ) →ₗ[ℝ] Matrix Pair Pair ℂ where
  toFun v := fromBlocks 0 (pauli v) (rev v) 0
  map_add' v w := by rw [map_add, map_add, fromBlocks_add, add_zero]
  map_smul' c v := by rw [map_smul, map_smul, RingHom.id_apply, fromBlocks_smul, smul_zero]
/-- Its two numbers. -/
def numbers (μ ν : ℂ) : Matrix Pair Pair ℂ := fromBlocks (ν • 1) 0 0 (μ • 1)

theorem agrees (R : Readings signs p l) (μ ν : ℂ) (i j : Fin 4) (ψ : Pair → B) (s : Pair) :
    idle l i j (wave p D (numbers μ ν) ψ) s = wave p D (numbers μ ν) (idle l i j ψ) s := by
  rcases subsingleton_or_nontrivial B with _ | _
  · exact Subsingleton.elim _ _
  · exact (single R).mpr ⟨1, 1, ν, μ, fun v => by rw [one_smul, one_smul]; rfl, rfl⟩ i j ψ s

theorem square (k : Fin 4) : pauli (Pi.single k 1) * rev (Pi.single k 1) = signs k • 1 ∧
    rev (Pi.single k 1) * pauli (Pi.single k 1) = signs k • 1 := by
  have s0 : signs 0 = 1 := by simp [signs, show Light.sign 3 0 = 1 from rfl]
  have s1 : signs 1 = -1 := by simp [signs, show Light.sign 3 1 = -1 from rfl]
  have s2 : signs 2 = -1 := by simp [signs, show Light.sign 3 2 = -1 from rfl]
  have s3 : signs 3 = -1 := by simp [signs, show Light.sign 3 3 = -1 from rfl]
  rw [pauli_her]
  refine ⟨?_, ?_⟩ <;> ext x y <;> fin_cases k <;> fin_cases x <;> fin_cases y <;>
    apply Complex.ext <;> simp [her, rev, ver, Matrix.mul_apply, Fin.sum_univ_two, s0, s1, s2, s3]

/-- **The ten constraints contain the one**, with the numbers -4 and -Λ. -/
theorem contained {Λ : ℝ} {ψ : Pair → B} (O : Obeys Λ p l ψ) (s : Pair) : wave p D (numbers (-4) (-Λ)) ψ s = 0 := by
  let F : Matrix Pair Pair ℂ := fromBlocks ((Λ / 4 : ℂ) • 1) 0 0 1
  have h : ∀ k, (fun u => p k (ψ u)) = act (-exchange Λ (step k)) ψ := fun k => funext fun u => by
    rw [eq_neg_of_add_eq_zero_left (O.steps k u)]
    simp only [act, Matrix.neg_apply, map_neg, neg_mul, sum_neg_distrib]
  have e : ∀ k, D (Pi.single k 1) * -exchange Λ (step k) = (-signs k) • F := fun k => by
    show fromBlocks _ _ _ _ * -fromBlocks (gen 0) (pauli (Pi.single k 1)) ((Λ / 4) • rev (Pi.single k 1)) (-(gen 0)ᴴ) = _
    have r : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (Λ / 4 : ℝ) • X = (Λ / 4 : ℂ) • X := fun X => by
      ext a b; simp [Matrix.smul_apply]
    rw [map_zero, Matrix.mul_neg, fromBlocks_multiply, neg_smul, fromBlocks_smul, r]
    congr 2 <;> simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, smul_zero, conjTranspose_zero, neg_zero,
      Matrix.mul_smul, (square k).1, (square k).2]
    rw [smul_comm]
  have n : numbers (-4) (-Λ) = (-4 : ℂ) • F := by
    unfold numbers F
    rw [fromBlocks_smul, smul_zero, smul_smul]
    congr 2; ring
  unfold wave
  simp only [h, act_act, e, act_smul, n, map_neg, map_ofNat]
  have u : ∀ k, sg B signs k * (-algebraMap ℂ B (signs k) * act F ψ s) = -act F ψ s := fun k => by
    have := sg_unit (B := B) k
    unfold sg at this ⊢
    linear_combination -(act F ψ s) * this
  simp only [u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **No part of the four.** Shifts of the clocks in some directions only do
    not agree with the idle constraints. If these turn each direction of a set
    into directions of the set, it contains no direction or all. -/
theorem none_or_all {m : ℕ} (U : Submodule ℝ (Fin (m + 3) → ℝ)) (h : ∀ (k : Skew (m + 2)), ∀ v ∈ U, k.1 v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  refine or_iff_not_imp_left.mpr fun ne => ?_
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff U).mp ne
  let i : Fin (m + 3) := 1
  let j : Fin (m + 3) := 2
  have si : Light.sign (m + 2) i = -1 := rfl
  have sj : Light.sign (m + 2) j = -1 := rfl
  have ij : i ≠ j := fun e => by have := congrArg Fin.val e; simp [i, j, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at this
  -- a direction in space that is square to v
  obtain ⟨a, av, aa⟩ : ∃ a : Fin (m + 3) → ℝ, form a v = 0 ∧ form a a ≠ 0 := by
    by_cases z : v i = 0 ∧ v j = 0
    · exact ⟨(Pi.single i 1 : Fin (m + 3) → ℝ), by rw [form_single, z.1, mul_zero], by rw [form_single, si]; simp⟩
    · refine ⟨v j • (Pi.single i 1 : Fin (m + 3) → ℝ) - v i • (Pi.single j 1 : Fin (m + 3) → ℝ), ?_, ?_⟩
      · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, form_single, smul_eq_mul, si, sj]; ring
      · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, form_single, smul_eq_mul, si, sj,
          Pi.single_eq_same, Pi.single_eq_of_ne ij, Pi.single_eq_of_ne ij.symm]
        intro e
        have : v i ^ 2 + v j ^ 2 = 0 := by linarith
        exact z ⟨by nlinarith [sq_nonneg (v i), sq_nonneg (v j)], by nlinarith [sq_nonneg (v i), sq_nonneg (v j)]⟩
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by by_contra c; push_neg at c; exact v0 (funext c)
  have ck : form (Pi.single k 1) v ≠ 0 := by
    rw [form_single]
    exact mul_ne_zero (fun e => by have := sign_unit (m := m + 2) k; rw [e, zero_mul] at this; exact zero_ne_one this) hk
  have ha : a ∈ U := by
    have := h (wedge a (Pi.single k 1)) v hv
    rw [wedge_apply, av, zero_smul, sub_zero] at this
    exact (U.smul_mem_iff ck).mp this
  refine Submodule.eq_top_iff'.mpr fun b => (U.smul_mem_iff aa).mp ?_
  have := h (wedge b a) a ha
  rw [wedge_apply] at this
  have s := U.add_mem this (U.smul_mem (form b a) ha)
  rwa [sub_add_cancel] at s

#print axioms differ
#print axioms closes_iff
#print axioms only
#print axioms single
#print axioms contained
#print axioms none_or_all
end One
