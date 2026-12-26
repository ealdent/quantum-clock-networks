import Motion

/- The symmetry can be broken. A universe in which a wave of constant
   strength travels through a spacetime of negative curvature: what the
   clocks do in it. -/
namespace Wave
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Frame Motion
open Light hiding ray

variable (α ε : ℝ)

/-- The interacting constraints. -/
noncomputable def p (i : Fin 4) : Derivation ℂ Fun Fun := P α ε (Pi.single i 1)

/-! ## The commutator as an idle constraint -/

/-- The amounts of the idle constraints in the commutator for two
    directions. -/
noncomputable def W (v v' : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fun :=
  amounts (cell (turned (P α ε) (fun v => om α ε (X v)) v v') u) (cell (turned (P α ε) (fun v => om' α ε (X v)) v v') w)

theorem com_P (v v' : Fin 4 → ℝ) : com (P α ε v) (P α ε v') = mix l (W α ε v v') :=
  (steps α ε).closed (fun _ => om_trace α ε _) (fun _ => om'_trace α ε _) (com_z α ε v v')

/-! ## What the clocks do -/

/-- Different constraints shift the readings differently. -/
theorem free (f : Fin 4 → Fun) (V : Fin 4 → Fin 4 → Fun) (hV : ∀ k m, V k m = - V m k) (h : ∑ k, f k • p α ε k + mix l V = 0) :
    (∀ k, f k = 0) ∧ ∀ k m, V k m = 0 := by
  have hz : ∀ i, ∑ k, f k * p α ε k (z i) = 0 := fun i => by
    have := DFunLike.congr_fun h (z i)
    rwa [Derivation.add_apply, Bend.sum_apply', mix_z hV, add_zero] at this
  let F : Fin 2 → Fin 2 → Fun := fun a b => ∑ k, f k * X (Pi.single k 1) a b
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
  have fz : ∀ k, f k = 0 := no_motion (pair (pair h2 h01) (pair h10 h3))
  refine ⟨fz, still_zero hV ?_⟩
  rw [← h]
  simp [fz]

/-- The numbers of the curvature. -/
noncomputable def r (i j k m : Fin 4) : Fun := sg Fun signs k * sg Fun signs m * W α ε (Pi.single i 1) (Pi.single j 1) k m

theorem bend (i j : Fin 4) : com (p α ε i) (p α ε j) = mix l fun k m => sg Fun signs k * sg Fun signs m * r α ε i j k m := by
  have s : ∀ k, sg Fun signs k * sg Fun signs k = 1 := fun k => by unfold sg; rw [← map_mul, unit, map_one]
  unfold p
  rw [com_P]
  congr 1
  funext k m
  unfold r
  linear_combination -(W α ε (Pi.single i 1) (Pi.single j 1) k m) * s k -
    (W α ε (Pi.single i 1) (Pi.single j 1) k m) * (sg Fun signs k * sg Fun signs k) * s m

/-- **The clocks of this universe.** Their shifts have the commutators of the
    symmetric pattern, except that two interacting constraints give a
    different idle constraint at each reading. -/
theorem curved : Curved signs (p α ε) l (r α ε) where
  clocks :=
    { unit := unit
      anti := l_anti
      turn := (steps α ε).idle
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
#print axioms free
end Wave
