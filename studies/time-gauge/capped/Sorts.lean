import Wavelength
import Possible

/- The assumptions of the last file can hold together, for waves with any number of levels. The energy of
   wave j is any bounded operator X j with mean zero in its quiet state p j, times a strength
   that the wave has from its entry on. -/
namespace Sorts
open Filter Topology Complex Bracket Comoving Excited Guests Abides Closes Lasting Wavelength Possible ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Waves of any kind.** Different waves do nothing to each other. -/
structure Kind (p X : ℕ → F →L[ℂ] F) : Prop where
  asks : ∀ j, Asks (p j)
  self : ∀ j, star (X j) = X j
  one : ∀ j, ‖X j‖ ≤ 1
  mean : ∀ j, Centred (p j) (X j)
  XX : ∀ i j, i ≠ j → Commute (X i) (X j)
  pX : ∀ i j, i ≠ j → Commute (p i) (X j)
  pp : ∀ i j, i ≠ j → Commute (p i) (p j)

/-- The quiet state p, moved for the angle φ by the energy X. -/
noncomputable def moved (p X : F →L[ℂ] F) (φ : ℝ) : F →L[ℂ] F := Shared.turn X φ * p * Shared.turn X (-φ)

omit [CompleteSpace F] in
theorem turn_with {T X : F →L[ℂ] F} (c : Commute T X) (φ : ℝ) : Commute T (Shared.turn X φ) := ((c.smul_right _).smul_right _).exp_right ℂ

omit [CompleteSpace F] in
theorem with_moved {T p X : F →L[ℂ] F} (a : Commute T p) (b : Commute T X) (φ : ℝ) : Commute T (moved p X φ) :=
  ((turn_with b φ).mul_right a).mul_right (turn_with b (-φ))

theorem back (X : F →L[ℂ] F) (φ : ℝ) : Shared.turn X (-φ) * Shared.turn X φ = 1 := by rw [← Shared.turn_add, neg_add_cancel, Shared.turn_zero]
theorem forth (X : F →L[ℂ] F) (φ : ℝ) : Shared.turn X φ * Shared.turn X (-φ) = 1 := by rw [← Shared.turn_add, add_neg_cancel, Shared.turn_zero]

theorem star_turn {X : F →L[ℂ] F} (s : star X = X) (φ : ℝ) : star (Shared.turn X φ) = Shared.turn X (-φ) := by
  have h : star ((φ : ℂ) • ((-I) • X)) = ((-φ : ℝ) : ℂ) • ((-I) • X) := by
    have h1 : star (φ : ℂ) = φ := conj_ofReal φ
    have h2 : star (-I) = I := by rw [star_neg]; change -(starRingEnd ℂ I) = I; rw [conj_I, neg_neg]
    rw [star_smul, star_smul, s, h1, h2, smul_smul, smul_smul]; congr 1; push_cast; ring
  unfold Shared.turn
  rw [NormedSpace.star_exp, h]

theorem moved_asks {p X : F →L[ℂ] F} (a : Asks p) (s : star X = X) (φ : ℝ) : Asks (moved p X φ) where
  twice := by
    unfold moved
    calc _ = Shared.turn X φ * p * (Shared.turn X (-φ) * Shared.turn X φ) * p * Shared.turn X (-φ) := by noncomm_ring
      _ = Shared.turn X φ * (p * p) * Shared.turn X (-φ) := by rw [back]; noncomm_ring
      _ = _ := by rw [a.twice]
  self := by
    unfold moved
    rw [star_mul, star_mul, star_turn s, star_turn s, a.self, neg_neg, mul_assoc]

theorem moved_mean {p X : F →L[ℂ] F} (c : Centred p X) (φ : ℝ) (z : ℂ) : Centred (moved p X φ) (z • X) := by
  unfold Centred at c ⊢
  have t1 := (turn_with (Commute.refl X) φ).eq
  have t2 := (turn_with (Commute.refl X) (-φ)).eq
  have e : 1 - moved p X φ = Shared.turn X φ * (1 - p) * Shared.turn X (-φ) := by
    unfold moved; rw [mul_sub, sub_mul, mul_one, forth]
  rw [e, mul_smul_comm, smul_mul_assoc]
  have : Shared.turn X φ * (1 - p) * Shared.turn X (-φ) * X * (Shared.turn X φ * (1 - p) * Shared.turn X (-φ)) = Shared.turn X φ * ((1 - p) * X * (1 - p)) * Shared.turn X (-φ) := by
    calc _ = Shared.turn X φ * (1 - p) * (Shared.turn X (-φ) * (X * Shared.turn X φ)) * (1 - p) * Shared.turn X (-φ) := by noncomm_ring
      _ = Shared.turn X φ * (1 - p) * (Shared.turn X (-φ) * Shared.turn X φ * X) * (1 - p) * Shared.turn X (-φ) := by rw [t1]; noncomm_ring
      _ = _ := by rw [back]; noncomm_ring
  rw [this, c]; simp

theorem moved_rate (p : F →L[ℂ] F) (X : F →L[ℂ] F) {φ : ℝ → ℝ} {φ' s : ℝ} (h : HasDerivAt φ φ' s) : HasDerivAt (fun s => moved p X (φ s)) ((I * φ') • br (moved p X (φ s)) X) s := by
  have d := ((Shared.turns X h).mul_const p).mul (Shared.turns X h.neg)
  refine d.congr_deriv ?_
  rw [ofReal_neg]
  exact Covers.both_turn (turn_with (Commute.refl X) _) _

/-- The strength of wave j. It is zero up to the entry and then rises towards e/s². -/
noncomputable def strength (e ν : ℝ) (j : ℕ) (s : ℝ) : ℝ := 2 * (e / 2) / s ^ 2 * χ (ν * s ^ 2 / (j + 1))
noncomputable def strength' (e ν : ℝ) (j : ℕ) (s : ℝ) : ℝ := deriv (strength e ν j) s
noncomputable def angle (e ν k g : ℝ) (j : ℕ) (s : ℝ) : ℝ := g * (k * (e / 4) * Ψ (ν * s ^ 2 / (j + 1)))

/-- An explicit universe with such waves. -/
noncomputable def sea (p X : ℕ → F →L[ℂ] F) (H : F →L[ℂ] F) (k ν e s₀ : ℝ) : Sea F where
  k := k
  r := 3
  ν := ν
  e := e
  s₀ := s₀
  H := H
  S j := max s₀ (Real.sqrt ((j + 1) / ν))
  q σ j s := moved (p j) (X j) (angle e ν k (way σ) j s)
  w j s := ((strength e ν j s : ℝ) : ℂ) • X j
  w' j s := ((strength' e ν j s : ℝ) : ℂ) • X j

section numbers
variable {e ν k : ℝ} {j : ℕ} {s : ℝ}

theorem strength_moves (sp : 0 < s) : HasDerivAt (strength e ν j) (strength' e ν j s) s := (strength_rate (e / 2) ν (j + 1) sp).differentiableAt.hasDerivAt

theorem strength_le (e0 : 0 ≤ e) (sp : 0 < s) : |strength e ν j s| ≤ e / s ^ 2 := by
  obtain ⟨c0, c1⟩ := χ_le (ν * s ^ 2 / (j + 1))
  unfold strength
  rw [abs_of_nonneg (by positivity), show 2 * (e / 2) = e by ring]
  exact mul_le_of_le_one_right (by positivity) c1

theorem strength_rate_le (e0 : 0 ≤ e) (sp : 0 < s) : |strength' e ν j s| ≤ 3 / s * (e / s ^ 2) := by
  obtain ⟨c0, c1⟩ := χ_le (ν * s ^ 2 / (j + 1))
  have c2 := (slope_le (ν * s ^ 2 / (j + 1))).1
  have d : strength' e ν j s = _ := (strength_rate (e / 2) ν (j + 1) sp).deriv
  rw [d, show 2 * (e / 2) = e by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ e / s ^ 2), mul_comm (3 / s)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (2 / s), abs_mul (2 / s), abs_of_nonneg (by positivity : 0 ≤ 2 / s), abs_of_nonneg c0]
  calc _ ≤ 2 / s * (1 / 2) + 2 / s * 1 := by gcongr
    _ = _ := by ring

theorem strength_off (h : ν * s ^ 2 ≤ j + 1) : strength e ν j s = 0 := by
  unfold strength; rw [χ_off ((div_le_one (by positivity)).mpr h), mul_zero]

theorem angle_moves (g : ℝ) (sp : 0 < s) (ν0 : 0 < ν) : HasDerivAt (angle e ν k g j) (g * (k * s) / 2 * strength e ν j s) s := by
  refine (angle_rate g k (e / 4) ν (j + 1) sp (by positivity) ν0).congr_deriv ?_
  unfold strength; ring
end numbers

/-- **The assumptions hold** for waves of any kind, for every pace k, every number ν of waves per volume and every matter
    H, if the waves are weak enough and the start is late enough. The sum of 1/volume over the entries has
    no bound. -/
theorem holds {p X : ℕ → F →L[ℂ] F} (K : Kind p X) {H : F →L[ℂ] F} (sH : star H = H) (Hp : ∀ j, Commute H (p j)) (HX : ∀ j, Commute H (X j)) {k ν e s₀ : ℝ} (k0 : 0 < k) (ν0 : 0 < ν) (e0 : 0 ≤ e) (s0 : 0 < s₀)
    (small : 3 / 2 * e * ν + 1 / (k * s₀) ^ 2 * ‖H‖ ≤ 1 / 2) : (sea p X H k ν e s₀).Holds := by
  have pos : ∀ {s}, s₀ ≤ s → 0 < s := fun hs => s0.trans_le hs
  have room : ∀ j : ℕ, (j : ℝ) + 1 ≤ ν * (max s₀ (Real.sqrt ((j + 1) / ν))) ^ 2 := fun j => by
    have h1 : ((j : ℝ) + 1) / ν ≤ (max s₀ (Real.sqrt ((j + 1) / ν))) ^ 2 := by
      calc _ = Real.sqrt ((j + 1) / ν) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    rw [div_le_iff₀ ν0] at h1; linarith
  have early : ∀ (j : ℕ) s, s₀ ≤ s → s < max s₀ (Real.sqrt ((j + 1) / ν)) → ν * s ^ 2 ≤ j + 1 := fun j s hs l => by
    have l' : s < Real.sqrt ((j + 1) / ν) := by
      rcases lt_max_iff.mp l with h | h
      · exact absurd hs (not_le.mpr h)
      · exact h
    have := (Real.lt_sqrt (pos hs).le).mp l'
    rw [lt_div_iff₀ ν0] at this; linarith
  have qX : ∀ σ i j, i ≠ j → ∀ s, Commute ((sea p X H k ν e s₀).q σ i s) (X j) := fun σ i j ne s => (with_moved (K.pX i j ne).symm (K.XX j i ne.symm) _).symm
  have cover : ∀ (j : ℕ) s, max s₀ (Real.sqrt ((j + 1) / ν)) ≤ s → e / s ^ 2 ≤ (sea p X H k ν e s₀).c j s := fun j s l => by
    have sp := pos ((le_max_left _ _).trans l)
    have Sp : 0 < max s₀ (Real.sqrt (((j : ℝ) + 1) / ν)) := s0.trans_le (le_max_left _ _)
    have h1 : s ^ (-(2 / 3) : ℝ) ≤ (max s₀ (Real.sqrt ((j + 1) / ν))) ^ (-(2 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos Sp l (by norm_num)
    have h2 : s ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ) = (s ^ 2)⁻¹ := by rw [← Real.rpow_add sp, ← Real.rpow_natCast s 2, ← Real.rpow_neg sp.le]; norm_num
    change _ ≤ e * (max s₀ (Real.sqrt ((j + 1) / ν))) ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)
    calc _ = e * (s ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)) := by rw [h2, div_eq_mul_inv]
      _ ≤ e * ((max s₀ (Real.sqrt ((j + 1) / ν))) ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)) := by gcongr
      _ = _ := by ring
  refine {
    s0 := s0, k0 := k0, r0 := by norm_num [sea], ν0 := ν0, e0 := e0, along := ?_, asks := fun σ j s _ => moved_asks (K.asks j) (K.self j) _, centred := fun σ j s _ => moved_mean (K.mean j) _ _, selfH := sH
    selfw := ?_, Hq := fun σ j s _ => with_moved (Hp j) (HX j) _, Hw := fun j s _ => (HX j).smul_right _, ww := fun i j ne s t _ _ => ((K.XX i j ne).smul_right _).smul_left _
    qw := fun σ i j ne s t _ _ => (qX σ i j ne s).smul_right _, qq := fun σ i j ne s _ => ?_, rate := ?_, late := ?_, from_start := fun j => le_max_left _ _, room := room, size := ?_, size' := ?_, small := small }
  · intro σ j
    refine ⟨fun s hs => ?_⟩
    have sp := pos hs
    set W := (sea p X H k ν e s₀).host with hW
    have own : br (W.q σ j s) (W.Q s) = br (W.q σ j s) (((strength e ν j s : ℝ) : ℂ) • X j) := by
      set m := max (W.count s) (j + 1) with hm
      have mem : j ∈ Finset.range m := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _))
      have eK : W.K s = ∑ i ∈ Finset.range m, W.w i s := by
        refine Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) fun i _ hi => ?_
        have l : ν * s ^ 2 ≤ i + 1 := ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.add_le_add_right (not_lt.mp fun x => hi (Finset.mem_range.mpr x)) 1)).le
        change ((strength e ν i s : ℝ) : ℂ) • X i = 0
        rw [strength_off l, ofReal_zero, zero_smul]
      set T := ∑ i ∈ (Finset.range m).erase j, W.w i s + ((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H with hT
      have eQ : W.Q s = ((strength e ν j s : ℝ) : ℂ) • X j + T := by unfold Host.Q; rw [eK, ← Finset.add_sum_erase _ _ mem, hT, add_assoc]; rfl
      have c : Commute (W.q σ j s) T := (Commute.sum_right _ _ _ fun i hi => (qX σ j i (Finset.ne_of_mem_erase hi).symm s).smul_right _).add_right ((with_moved (Hp j) (HX j) _).symm.smul_right _)
      rw [eQ]; unfold br; rw [mul_add, add_mul, c.eq]; abel
    refine ((moved_rate (p j) (X j) (angle_moves (e := e) (k := k) (j := j) (way σ) sp ν0)).hasDerivWithinAt).congr_deriv ?_
    change _ = (I * (W.pace σ s : ℝ) / 2) • br (W.q σ j s) (W.Q s)
    rw [own]
    have e1 : ∀ (c : ℂ) (A B : F →L[ℂ] F), br A (c • B) = c • br A B := fun c A B => by unfold br; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [e1, smul_smul]
    refine congrArg₂ (· • ·) ?_ rfl
    change _ = I * ((way σ * (k * s) : ℝ) : ℂ) / 2 * _
    push_cast; ring
  · intro j s _
    change star (((strength e ν j s : ℝ) : ℂ) • X j) = _
    rw [star_smul, K.self j]; congr 1; exact conj_ofReal _
  · exact with_moved (with_moved (K.pp i j ne).symm (K.pX j i ne.symm) _).symm (qX σ i j ne s) _
  · intro j s hs
    exact ((strength_moves (pos hs)).ofReal_comp.smul_const (X j)).hasDerivWithinAt
  · intro j s hs l
    change ((strength e ν j s : ℝ) : ℂ) • X j = 0
    rw [strength_off (early j s hs l), ofReal_zero, zero_smul]
  · intro j s l
    have sp := pos ((le_max_left _ _).trans l)
    change ‖((strength e ν j s : ℝ) : ℂ) • X j‖ ≤ _
    rw [norm_smul, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (K.one j)).trans ((strength_le e0 sp).trans (cover j s l))
  · intro j s l
    have sp := pos ((le_max_left _ _).trans l)
    change ‖((strength' e ν j s : ℝ) : ℂ) • X j‖ ≤ 3 / s * _
    rw [norm_smul, norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (K.one j)).trans ((strength_rate_le e0 sp).trans ?_)
    have := cover j s l
    gcongr

/-- **A pair of levels** is one kind of wave: the quiet state is where d gives zero, and the energy is d + d†. -/
theorem pairs {d : ℕ → F →L[ℂ] F} (t : Pairs.Two d) : Kind (fun j => star (d j) * d j) (fun j => Possible.X (d j)) where
  asks j := by
    refine ⟨?_, by rw [star_mul, star_star]⟩
    have h := dsd (t.zero j) (t.one j)
    calc _ = star (d j) * (d j * star (d j) * d j) := by noncomm_ring
      _ = _ := by rw [h]
  self j := by unfold Possible.X; rw [star_add, star_star, add_comm]
  one j := by
    have h := CStarRing.norm_star_mul_self (x := Possible.X (d j))
    have s : star (Possible.X (d j)) = Possible.X (d j) := by unfold Possible.X; rw [star_add, star_star, add_comm]
    rw [s, XX (t.zero j) (t.one j)] at h
    have one : ‖(1 : F →L[ℂ] F)‖ ≤ 1 := norm_id_le
    nlinarith [norm_nonneg (Possible.X (d j))]
  mean j := by
    have z := t.zero j
    have z' : star (d j) * star (d j) = 0 := by rw [← star_mul, z, star_zero]
    have e : 1 - star (d j) * d j = d j * star (d j) := by rw [← t.one j]; abel
    unfold Centred Possible.X
    rw [e]
    calc _ = d j * star (d j) * (d j * d j) * star (d j) + d j * (star (d j) * star (d j)) * d j * star (d j) := by noncomm_ring
      _ = 0 := by rw [z, z']; simp
  XX i j ne := by
    have a := Throng.d_star t ne; have b := Throng.star_star' t ne
    exact ((t.apart i j ne).add_right a).add_left ((t.apart' i j ne).add_right b)
  pX i j ne := (Throng.num_d t ne).add_right (Throng.num_star t ne)
  pp i j ne := (Throng.num_star t ne).mul_right (Throng.num_d t ne)

#print axioms moved_mean
#print axioms moved_rate
#print axioms holds
#print axioms pairs
end Sorts
