import Motion

/- The symmetry can be broken. A universe in which a wave of constant
   strength travels through a spacetime of negative curvature: what the
   clocks do in it. -/
namespace Wave
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Motion
open Light hiding ray

/-- The interacting constraints. -/
noncomputable def p (α ε : ℝ) (i : Fin 4) : Derivation ℂ Fn Fn := P α ε (Pi.single i 1)
/-- The idle constraints. -/
noncomputable def l (i j : Fin 4) : Derivation ℂ Fn Fn := L (spin i j)

theorem l_anti (i j : Fin 4) : l i j = - l j i := by
  have e : spin i j = (-1 : ℝ) • spin j i + (0 : ℝ) • spin j i + (0 : ℝ) • spin j i + (0 : ℝ) • spin j i := by
    refine Subtype.ext (LinearMap.ext fun v => funext fun r => ?_)
    show Table.turn _ i j v r = (-1 : ℝ) * Table.turn _ j i v r + 0 * Table.turn _ j i v r + 0 * Table.turn _ j i v r +
      0 * Table.turn _ j i v r
    unfold Table.turn; ring
  unfold l
  refine Derivation.ext fun f => ?_
  rw [L_comb e]
  simp only [Derivation.add_apply, Derivation.smul_apply, Derivation.neg_apply, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_zero]
  module

theorem mix_six {W : Fin 4 → Fin 4 → Fn} (hW : ∀ k m, W k m = - W m k) (f : Fn) : mix l W f =
    W 0 1 * l 0 1 f + W 0 2 * l 0 2 f + W 0 3 * l 0 3 f + W 1 2 * l 1 2 f + W 1 3 * l 1 3 f + W 2 3 * l 2 3 f := by
  have t : ∀ k m, W k m * l k m f = W m k * l m k f := fun k m => by
    rw [hW k m, l_anti k m, Derivation.neg_apply]; ring
  have o : ∀ k, W k k * l k k f = 0 := fun k => by
    have h : l k k f = - l k k f := by
      conv_lhs => rw [l_anti k k]
      rfl
    have h' : l k k f = 0 := by
      have two := two (K := ℂ) (B := Fn)
      linear_combination (algebraMap ℂ Fn 2⁻¹) * h - (l k k f) * two
    rw [h', mul_zero]
  have two := two (K := ℂ) (B := Fn)
  rw [mix_apply]
  simp only [Fin.sum_univ_four]
  rw [o, o, o, o, t 1 0, t 2 0, t 3 0, t 2 1, t 3 1, t 3 2]
  linear_combination (W 0 1 * l 0 1 f + W 0 2 * l 0 2 f + W 0 3 * l 0 3 f + W 1 2 * l 1 2 f + W 1 3 * l 1 3 f +
    W 2 3 * l 2 3 f) * two

/-- What a mix of idle constraints does to the basis. -/
noncomputable def turns (W : Fin 4 → Fin 4 → Fn) : Fin 2 → Fin 2 → Fn
  | 0, 0 => -(num (1 / 2) * W 0 3 + num (Complex.I / 2) * W 1 2)
  | 0, 1 => num (1 / 2) * (W 1 3 - W 0 1) + num (Complex.I / 2) * (W 0 2 - W 2 3)
  | 1, 0 => -(num (1 / 2) * (W 1 3 + W 0 1) + num (Complex.I / 2) * (W 0 2 + W 2 3))
  | 1, 1 => num (1 / 2) * W 0 3 + num (Complex.I / 2) * W 1 2
noncomputable def turns' (W : Fin 4 → Fin 4 → Fn) : Fin 2 → Fin 2 → Fn
  | 0, 0 => -(num (1 / 2) * W 0 3 - num (Complex.I / 2) * W 1 2)
  | 0, 1 => num (1 / 2) * (W 1 3 - W 0 1) - num (Complex.I / 2) * (W 0 2 - W 2 3)
  | 1, 0 => -(num (1 / 2) * (W 1 3 + W 0 1) - num (Complex.I / 2) * (W 0 2 + W 2 3))
  | 1, 1 => num (1 / 2) * W 0 3 - num (Complex.I / 2) * W 1 2

theorem mix_u {W : Fin 4 → Fin 4 → Fn} (hW : ∀ k m, W k m = - W m k) (a b : Fin 2) :
    mix l W (u a b) = u a 0 * turns W 0 b + u a 1 * turns W 1 b := by
  rw [mix_six hW]
  simp only [l, L_u]
  rw [gen_spin (by decide : (0 : Fin 4) < 1), gen_spin (by decide : (0 : Fin 4) < 2), gen_spin (by decide : (0 : Fin 4) < 3),
    gen_spin (by decide : (1 : Fin 4) < 2), gen_spin (by decide : (1 : Fin 4) < 3), gen_spin (by decide : (2 : Fin 4) < 3),
    gen_spin (by decide : (0 : Fin 4) < 1), gen_spin (by decide : (0 : Fin 4) < 2), gen_spin (by decide : (0 : Fin 4) < 3),
    gen_spin (by decide : (1 : Fin 4) < 2), gen_spin (by decide : (1 : Fin 4) < 3), gen_spin (by decide : (2 : Fin 4) < 3)]
  refine look_ext fun x => ?_
  revert b
  refine pair ?_ ?_ <;> simp [tab, turns] <;> ring

theorem mix_w {W : Fin 4 → Fin 4 → Fn} (hW : ∀ k m, W k m = - W m k) (a b : Fin 2) :
    mix l W (w a b) = w a 0 * turns' W 0 b + w a 1 * turns' W 1 b := by
  rw [mix_six hW]
  simp only [l, L_w]
  rw [gen_spin (by decide : (0 : Fin 4) < 1), gen_spin (by decide : (0 : Fin 4) < 2), gen_spin (by decide : (0 : Fin 4) < 3),
    gen_spin (by decide : (1 : Fin 4) < 2), gen_spin (by decide : (1 : Fin 4) < 3), gen_spin (by decide : (2 : Fin 4) < 3),
    gen_spin (by decide : (0 : Fin 4) < 1), gen_spin (by decide : (0 : Fin 4) < 2), gen_spin (by decide : (0 : Fin 4) < 3),
    gen_spin (by decide : (1 : Fin 4) < 2), gen_spin (by decide : (1 : Fin 4) < 3), gen_spin (by decide : (2 : Fin 4) < 3)]
  refine look_ext fun x => ?_
  revert b
  refine pair ?_ ?_ <;> simp [tab, turns'] <;> ring

theorem mix_z {W : Fin 4 → Fin 4 → Fn} (hW : ∀ k m, W k m = - W m k) (i : Fin 5) : mix l W (z i) = 0 := by
  rw [mix_six hW]
  simp only [l, L_z, mul_zero, add_zero]

/-- Two equations with two unknowns. -/
theorem cancel {a b c d s t : Fn} (det : a * d - b * c = 1) (h1 : a * s + b * t = 0) (h2 : c * s + d * t = 0) :
    s = 0 ∧ t = 0 :=
  ⟨by linear_combination d * h1 - b * h2 - s * det, by linear_combination a * h2 - c * h1 - t * det⟩

/-- Amounts that do nothing are zero. -/
theorem still_zero {W : Fin 4 → Fin 4 → Fn} (hW : ∀ k m, W k m = - W m k) (h : mix l W = 0) : ∀ k m, W k m = 0 := by
  have hu : ∀ b, turns W 0 b = 0 ∧ turns W 1 b = 0 := fun b =>
    cancel det_u (by rw [← mix_u hW, h]; rfl) (by rw [← mix_u hW, h]; rfl)
  have hw : ∀ b, turns' W 0 b = 0 ∧ turns' W 1 b = 0 := fun b =>
    cancel det_w (by rw [← mix_w hW, h]; rfl) (by rw [← mix_w hW, h]; rfl)
  have six : ∀ x, look x (W 0 1) = 0 ∧ look x (W 0 2) = 0 ∧ look x (W 0 3) = 0 ∧ look x (W 1 2) = 0 ∧
      look x (W 1 3) = 0 ∧ look x (W 2 3) = 0 := fun x => by
    have h1 := congrArg (look x) (hu 0).1
    have h2 := congrArg (look x) (hu 0).2
    have h3 := congrArg (look x) (hu 1).1
    have h1' := congrArg (look x) (hw 0).1
    have h2' := congrArg (look x) (hw 0).2
    have h3' := congrArg (look x) (hw 1).1
    simp only [turns, turns', map_neg, map_add, map_sub, map_mul, look_num, map_zero] at h1 h2 h3 h1' h2' h3'
    have I2 := Complex.I_mul_I
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -(1 / 2) * (h2 + h3 + h2' + h3')
    · linear_combination (Complex.I / 2) * (h2 - h3 - h2' + h3') + (look x (W 0 2)) * I2
    · linear_combination -h1 - h1'
    · linear_combination Complex.I * (h1 - h1') + (look x (W 1 2)) * I2
    · linear_combination (1 / 2) * (h3 + h3' - h2 - h2')
    · linear_combination (Complex.I / 2) * (h2 + h3 - h2' - h3') + (look x (W 2 3)) * I2
  have same : ∀ x k, look x (W k k) = 0 := fun x k => by
    have := congrArg (look x) (hW k k)
    rw [map_neg] at this
    linear_combination (1 / 2) * this
  have flip : ∀ x k m, look x (W m k) = 0 → look x (W k m) = 0 := fun x k m h => by
    rw [hW k m, map_neg, h, neg_zero]
  intro k m
  refine look_ext fun x => ?_
  rw [map_zero]
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := six x
  fin_cases k <;> fin_cases m
  · exact same x _
  · exact h01
  · exact h02
  · exact h03
  · exact flip x _ _ h01
  · exact same x _
  · exact h12
  · exact h13
  · exact flip x _ _ h02
  · exact flip x _ _ h12
  · exact same x _
  · exact h23
  · exact flip x _ _ h03
  · exact flip x _ _ h13
  · exact flip x _ _ h23
  · exact same x _

/-! ## The commutator as an idle constraint -/

/-- A turn of the directions, seen from the reading. -/
noncomputable def cell (t y : Fin 2 → Fin 2 → Fn) (a b : Fin 2) : Fn :=
  match a with
  | 0 => y 1 1 * (t 0 0 * y 0 b + t 0 1 * y 1 b) - y 0 1 * (t 1 0 * y 0 b + t 1 1 * y 1 b)
  | 1 => y 0 0 * (t 1 0 * y 0 b + t 1 1 * y 1 b) - y 1 0 * (t 0 0 * y 0 b + t 0 1 * y 1 b)

theorem cell_trace {t y : Fin 2 → Fin 2 → Fn} (h : t 1 1 = - t 0 0) : cell t y 1 1 = - cell t y 0 0 := by
  simp only [cell, h]; ring

theorem cell_back {t y : Fin 2 → Fin 2 → Fn} (det : y 0 0 * y 1 1 - y 0 1 * y 1 0 = 1) (b : Fin 2) :
    ∀ a, y a 0 * cell t y 0 b + y a 1 * cell t y 1 b = t a 0 * y 0 b + t a 1 * y 1 b := by
  refine pair ?_ ?_ <;> simp only [cell]
  · linear_combination (t 0 0 * y 0 b + t 0 1 * y 1 b) * det
  · linear_combination (t 1 0 * y 0 b + t 1 1 * y 1 b) * det

/-- The amounts of the six idle constraints in a turn A of the basis. -/
noncomputable def amounts (A A' : Fin 2 → Fin 2 → Fn) : Fin 4 → Fin 4 → Fn
  | 0, 1 => -(num (1 / 2) * (A 0 1 + A 1 0 + A' 0 1 + A' 1 0))
  | 1, 0 => num (1 / 2) * (A 0 1 + A 1 0 + A' 0 1 + A' 1 0)
  | 0, 2 => num (Complex.I / 2) * (A 1 0 - A 0 1 - A' 1 0 + A' 0 1)
  | 2, 0 => -(num (Complex.I / 2) * (A 1 0 - A 0 1 - A' 1 0 + A' 0 1))
  | 0, 3 => -(A 0 0 + A' 0 0)
  | 3, 0 => A 0 0 + A' 0 0
  | 1, 2 => num Complex.I * (A 0 0 - A' 0 0)
  | 2, 1 => -(num Complex.I * (A 0 0 - A' 0 0))
  | 1, 3 => -(num (1 / 2) * (A 1 0 - A 0 1 + A' 1 0 - A' 0 1))
  | 3, 1 => num (1 / 2) * (A 1 0 - A 0 1 + A' 1 0 - A' 0 1)
  | 2, 3 => num (Complex.I / 2) * (A 0 1 + A 1 0 - A' 0 1 - A' 1 0)
  | 3, 2 => -(num (Complex.I / 2) * (A 0 1 + A 1 0 - A' 0 1 - A' 1 0))
  | _, _ => 0

theorem amounts_anti (A A' : Fin 2 → Fin 2 → Fn) (k m : Fin 4) : amounts A A' k m = - amounts A A' m k := by
  fin_cases k <;> fin_cases m <;> simp only [amounts, neg_neg, neg_zero]

theorem amounts_turns {A A' : Fin 2 → Fin 2 → Fn} (h : A 1 1 = - A 0 0) : ∀ a b, turns (amounts A A') a b = A a b := by
  have I2 := Complex.I_mul_I
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;> refine look_ext fun x => ?_ <;>
    simp only [turns, amounts, h, map_neg, map_add, map_sub, map_mul, look_num]
  · linear_combination -(1 / 2) * (look x (A 0 0) - look x (A' 0 0)) * I2
  · linear_combination -(1 / 2) * (look x (A 0 1) - look x (A' 0 1)) * I2
  · linear_combination -(1 / 2) * (look x (A 1 0) - look x (A' 1 0)) * I2
  · linear_combination (1 / 2) * (look x (A 0 0) - look x (A' 0 0)) * I2

theorem amounts_turns' {A A' : Fin 2 → Fin 2 → Fn} (h : A' 1 1 = - A' 0 0) : ∀ a b, turns' (amounts A A') a b = A' a b := by
  have I2 := Complex.I_mul_I
  refine pair (pair ?_ ?_) (pair ?_ ?_) <;> refine look_ext fun x => ?_ <;>
    simp only [turns', amounts, h, map_neg, map_add, map_sub, map_mul, look_num]
  · linear_combination (1 / 2) * (look x (A 0 0) - look x (A' 0 0)) * I2
  · linear_combination (1 / 2) * (look x (A 0 1) - look x (A' 0 1)) * I2
  · linear_combination (1 / 2) * (look x (A 1 0) - look x (A' 1 0)) * I2
  · linear_combination -(1 / 2) * (look x (A 0 0) - look x (A' 0 0)) * I2

variable (α ε : ℝ)

/-- The amounts of the idle constraints in the commutator for two
    directions. -/
noncomputable def W (v v' : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fn :=
  amounts (cell (turned α ε v v') u) (cell (turned' α ε v v') w)

theorem com_P (v v' : Fin 4 → ℝ) : com (P α ε v) (P α ε v') = mix l (W α ε v v') := by
  have anti := amounts_anti (cell (turned α ε v v') u) (cell (turned' α ε v v') w)
  refine shift_ext (fun i => ?_) (fun a b => ?_) fun a b => ?_
  · exact (com_z α ε v v' i).trans (mix_z anti i).symm
  · refine (com_u α ε v v' a b).trans (Eq.trans ?_ (mix_u anti a b).symm)
    rw [amounts_turns (cell_trace (turned_trace α ε v v')), amounts_turns (cell_trace (turned_trace α ε v v')),
      cell_back det_u]
  · refine (com_w α ε v v' a b).trans (Eq.trans ?_ (mix_w anti a b).symm)
    rw [amounts_turns' (cell_trace (turned'_trace α ε v v')), amounts_turns' (cell_trace (turned'_trace α ε v v')),
      cell_back det_w]

/-! ## What the clocks do -/

theorem e_sign (k m : Fin 4) : Light.sign 3 k * δ k m = Light.sign 3 m * δ m k := by
  unfold δ
  by_cases h : k = m
  · rw [h]
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

theorem signs_d (j k : Fin 4) : d signs j k = ((d (Light.sign 3) j k : ℝ) : ℂ) := by
  unfold d δ signs
  split_ifs <;> simp

theorem spin_step (i j k : Fin 4) : com (l i j) (p α ε k) = d signs j k • p α ε i - d signs i k • p α ε j := by
  have e : (spin i j).1 (Pi.single k 1) = d (Light.sign 3) j k • (Pi.single i 1 : Fin 4 → ℝ) +
      (-d (Light.sign 3) i k) • (Pi.single j 1 : Fin 4 → ℝ) := by
    funext r
    show Table.turn _ i j _ r = _
    simp only [Table.turn, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, δ]; ring
  unfold l p
  rw [L_P, P_comb α ε e, signs_d, signs_d]
  refine Derivation.ext fun f => ?_
  simp only [Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, Complex.ofReal_neg]
  module

theorem spin_spin (i j k m : Fin 4) : com (l i j) (l k m) =
    d signs j k • l i m - d signs i k • l j m - d signs j m • l i k + d signs i m • l j k := by
  have e : comm (spin i j) (spin k m) = d (Light.sign 3) j k • spin i m + (-d (Light.sign 3) i k) • spin j m +
      (-d (Light.sign 3) j m) • spin i k + d (Light.sign 3) i m • spin j k := by
    refine Subtype.ext (LinearMap.ext fun v => funext fun r => ?_)
    show Table.turn _ i j (Table.turn _ k m v) r - Table.turn _ k m (Table.turn _ i j v) r =
      d _ j k * Table.turn _ i m v r + (-d _ i k) * Table.turn _ j m v r + (-d _ j m) * Table.turn _ i k v r +
        d _ i m * Table.turn _ j k v r
    simp only [Table.turn, d]
    linear_combination -(δ r k * Light.sign 3 j * v j) * e_sign m i + (δ r k * Light.sign 3 i * v i) * e_sign m j +
      (δ r m * Light.sign 3 j * v j) * e_sign k i - (δ r m * Light.sign 3 i * v i) * e_sign k j
  unfold l
  rw [L_L, L_comb e]
  simp only [signs_d]
  refine Derivation.ext fun f => ?_
  simp only [Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, Complex.ofReal_neg]
  module

/-- Different constraints shift the readings differently. -/
theorem free (f : Fin 4 → Fn) (V : Fin 4 → Fin 4 → Fn) (hV : ∀ k m, V k m = - V m k) (h : ∑ k, f k • p α ε k + mix l V = 0) :
    (∀ k, f k = 0) ∧ ∀ k m, V k m = 0 := by
  have hz : ∀ i, ∑ k, f k * p α ε k (z i) = 0 := fun i => by
    have := DFunLike.congr_fun h (z i)
    rwa [Derivation.add_apply, Bend.sum_apply', mix_z hV, add_zero] at this
  let F : Fin 2 → Fin 2 → Fn := fun a b => ∑ k, f k * X (Pi.single k 1) a b
  have h0 : num (1 / 2) * (F 0 1 + F 1 0) = 0 := by
    rw [← hz 0]
    simp only [p, P_z, go, ex, F, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have h2 : F 0 0 = 0 := by
    have : F 0 0 - num (1 / 2) * (F 0 1 + F 1 0) * (num α * z 2 + num ε * z 3) = 0 := by
      rw [← hz 2]
      simp only [p, P_z, go, ex, F, ← sum_add_distrib, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rwa [h0, zero_mul, sub_zero] at this
  have h3 : F 1 1 = 0 := by
    have : F 1 1 - num (1 / 2) * (F 0 1 + F 1 0) * (num (2 - α) * z 3) = 0 := by
      rw [← hz 3]
      simp only [p, P_z, go, ex, F, ← sum_add_distrib, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rwa [h0, zero_mul, sub_zero] at this
  have h4 : num (Complex.I / 2) * (F 0 1 - F 1 0) = 0 := by
    have : num (Complex.I / 2) * (F 0 1 - F 1 0) - num (1 / 2) * (F 0 1 + F 1 0) * z 4 = 0 := by
      rw [← hz 4]
      simp only [p, P_z, go, ex, ey, F, ← sum_add_distrib, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rwa [h0, zero_mul, sub_zero] at this
  have I2 := Complex.I_mul_I
  have h01 : F 0 1 = 0 := look_ext fun x => by
    have a := congrArg (look x) h0
    have b := congrArg (look x) h4
    simp only [map_mul, map_add, map_sub, look_num, map_zero] at a b ⊢
    linear_combination a - Complex.I * b + (1 / 2) * (look x (F 0 1) - look x (F 1 0)) * I2
  have h10 : F 1 0 = 0 := look_ext fun x => by
    have a := congrArg (look x) h0
    have b := congrArg (look x) h4
    simp only [map_mul, map_add, map_sub, look_num, map_zero] at a b ⊢
    linear_combination a + Complex.I * b - (1 / 2) * (look x (F 0 1) - look x (F 1 0)) * I2
  -- the matrix of f itself
  let M : Fin 2 → Fin 2 → Fn := fun c d => ∑ k, f k * num (pauli (Pi.single k 1) c d)
  have split : ∀ a b, F a b = w b 0 * (u a 0 * M 0 0 + u a 1 * M 1 0) + w b 1 * (u a 0 * M 0 1 + u a 1 * M 1 1) := fun a b => by
    simp only [F, M, X, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  obtain ⟨a0, a1⟩ := cancel det_w ((split 0 0).symm.trans h2) ((split 0 1).symm.trans h01)
  obtain ⟨b0, b1⟩ := cancel det_w ((split 1 0).symm.trans h10) ((split 1 1).symm.trans h3)
  obtain ⟨m00, m10⟩ := cancel det_u a0 b0
  obtain ⟨m01, m11⟩ := cancel det_u a1 b1
  have fz : ∀ k, f k = 0 := fun k => look_ext fun x => by
    have a := congrArg (look x) m00
    have b := congrArg (look x) m01
    have c := congrArg (look x) m10
    have e := congrArg (look x) m11
    simp only [M, Fin.sum_univ_four] at a b c e
    simp [pauli] at a b c e
    rw [map_zero]
    fin_cases k
    · show look x (f 0) = 0; linear_combination (1 / 2) * (a + e)
    · show look x (f 1) = 0; linear_combination (1 / 2) * (b + c)
    · show look x (f 2) = 0; linear_combination (Complex.I / 2) * (b - c) + look x (f 2) * I2
    · show look x (f 3) = 0; linear_combination (1 / 2) * (a - e)
  refine ⟨fz, still_zero hV ?_⟩
  rw [← h]
  simp [fz]

/-- The numbers of the curvature. -/
noncomputable def r (i j k m : Fin 4) : Fn := sg Fn signs k * sg Fn signs m * W α ε (Pi.single i 1) (Pi.single j 1) k m

theorem unit (i : Fin 4) : signs i * signs i = 1 := by
  unfold signs
  rw [← Complex.ofReal_mul, sign_unit, Complex.ofReal_one]

theorem bend (i j : Fin 4) : com (p α ε i) (p α ε j) = mix l fun k m => sg Fn signs k * sg Fn signs m * r α ε i j k m := by
  have s : ∀ k, sg Fn signs k * sg Fn signs k = 1 := fun k => by unfold sg; rw [← map_mul, unit, map_one]
  unfold p
  rw [com_P]
  congr 1
  funext k m
  unfold r
  linear_combination -(W α ε (Pi.single i 1) (Pi.single j 1) k m) * s k -
    (W α ε (Pi.single i 1) (Pi.single j 1) k m) * (sg Fn signs k * sg Fn signs k) * s m

/-- **The clocks of this universe.** Their shifts have the commutators of the
    symmetric pattern, except that two interacting constraints give a
    different idle constraint at each reading. -/
theorem curved : Curved signs (p α ε) l (r α ε) where
  clocks :=
    { unit := unit
      anti := l_anti
      turn := spin_step α ε
      table := spin_spin
      free := free α ε
      shut := fun i j => ⟨0, _, by simpa using bend α ε i j⟩ }
  last i j k m := by
    unfold r W
    rw [amounts_anti _ _ k m]; ring
  bend := bend α ε

theorem conjugate : Conjugate bar (p α ε) l where
  num c := look_ext fun x => by rw [look_bar, AlgHom.commutes, AlgHom.commutes]; rfl
  back b := look_ext fun x => by rw [look_bar, look_bar, star_star]
  steps i b := (go_tangent α ε _).bar (P_co α ε _) b
  spins i j b := (turn_tangent _).bar (L_co _) b
  values b h := look_ext fun x => (h (look x) (look_bar x)).trans (map_zero _).symm

#print axioms curved
#print axioms conjugate
#print axioms com_P
#print axioms still_zero
#print axioms mix_u
end Wave
