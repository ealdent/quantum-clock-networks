import Alltogether

/- **Two ways to share a quantum.** An atom with two levels and one wave `l` of the light share a quantum: the atom goes up when it takes the quantum, and it goes down when it gives it back. There are two ways in which this can stay as it is, and they have different energies (`joined`). A third wave `c` makes up for the difference. The state of this file is the sum of both ways, and in the second one the wave `c` has one quantum more (`moved`). The size of a closed universe is part of it, with a wave `k` that is tied to it. The state never changes (`moved_still`), and in it the chance to find the atom up is one half (`moved_half`). But the level of the atom is tied to the wave `c` (`moved_joined`). `moved_histories` has the histories with all errors. What follows from it is in `Movedatom`. -/
namespace Twoways
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only shown
open Stored Waveclocks Overtones Travels Anyroom
open Atomlight Truecounts Strength Truelight
open Friedmann (link burst term)
open Populated Onestate Oneatom Alltogether
open Lawstands (Two level glow_one dim_only)

section law
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {U₀ M : ℝ → V ≃ₗᵢ[ℂ] V}

/-- **Two levels that are joined.** The additional energy `H` leads from `α` to `β` and back with the strength `q`. The two have the energies `E` and `F` without it. If `x α + y β` has the sharp energy `d` in the usual equations for two levels, the law only turns it. -/
theorem joined {H : V →L[ℂ] V} (h : Evolves U₀ M fun _ => H) {α β : V} {q E F x y d : ℝ} (ha : H α = (q : ℂ) • β) (hb : H β = (q : ℂ) • α) (ra : ∀ t, U₀ t α = turn (-E * t) • α) (rb : ∀ t, U₀ t β = turn (-F * t) • β)
    (h1 : E * x + q * y = d * x) (h2 : F * y + q * x = d * y) (t : ℝ) : M t ((x : ℂ) • α + (y : ℂ) • β) = turn (-d * t) • ((x : ℂ) • α + (y : ℂ) • β) := by
  have one : ∀ (e : ℝ) t, turn (-e * t) * turn ((e - d) * t) = turn (-d * t) := fun e t => by rw [← turn_add]; congr 1; ring
  have on : ∀ t, U₀ t ((turn ((E - d) * t) * x) • α + (turn ((F - d) * t) * y) • β) = turn (-d * t) • ((x : ℂ) • α + (y : ℂ) • β) := fun t => by
    rw [map_add, map_smul, map_smul, ra, rb, smul_smul, smul_smul, mul_right_comm, mul_comm (turn _) (turn (-E * t)), one, mul_right_comm, mul_comm (turn _) (turn (-F * t)), one, smul_add, smul_smul, smul_smul]
  have p := Onlywaves.path h (y := fun t => (turn ((E - d) * t) * x) • α + (turn ((F - d) * t) * y) • β) (x := (x : ℂ) • α + (y : ℂ) • β) (by simp [turn]) (fun t => by
    have da := (((Anyroom.turn_moves (E - d) t).mul_const (x : ℂ)).smul_const α).add (((Anyroom.turn_moves (F - d) t).mul_const (y : ℂ)).smul_const β)
    refine da.congr_deriv ?_
    have e : (U₀ t).symm (H (U₀ t ((turn ((E - d) * t) * x) • α + (turn ((F - d) * t) * y) • β))) = (turn ((E - d) * t) * (q * y)) • α + (turn ((F - d) * t) * (q * x)) • β := by
      rw [Onlywaves.back_eq, on, map_add, map_smul, map_smul, map_smul, map_add, map_smul, map_smul, ha, hb, ra, rb]
      simp only [smul_add, smul_smul]
      rw [mul_right_comm, mul_comm (turn _) (turn (-E * t)), one, mul_right_comm (turn _) _ (turn (-F * t)), mul_comm (turn _) (turn (-F * t)), one, add_comm]
      congr 2 <;> ring
    rw [e, smul_add, smul_smul, smul_smul]
    have c1 : ((q * y : ℝ) : ℂ) = ((d - E) * x : ℝ) := by congr 1; linarith
    have c2 : ((q * x : ℝ) : ℂ) = ((d - F) * y : ℝ) := by congr 1; linarith
    push_cast at c1 c2
    rw [c1, c2]
    congr 2 <;> push_cast <;> ring) t
  rw [p, on]

end law

section state
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {G Gu Gl : ℕ → W} {k l c : κ} {n₀ : κ →₀ ℕ} {M K : ℕ}

/-- Quanta that are put into a state with a big bang are added to its pattern. -/
theorem put_burst (q n : κ →₀ ℕ) : adjoint (take (W := W) q) (burst G k n M K) = burst G k (n + q) M K := by
  rw [burst, map_smul, map_sum, burst]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [term, put_only, term, add_right_comm]

omit [Countable κ] in
/-- The pattern of a state with a big bang has fixed numbers of quanta in all waves but one. -/
theorem far (ck : c ≠ k) {G' : ℕ → W} {n n' : κ →₀ ℕ} (h : n c ≠ n' c) : ⟪burst G k n M K, burst G' k n' M K⟫_ℂ = 0 := by
  classical
  rw [burst, burst, inner_smul_left, inner_smul_right, sum_inner, Finset.sum_eq_zero fun i _ => ?_, mul_zero, mul_zero]
  rw [inner_sum, Finset.sum_eq_zero fun j _ => ?_]
  rw [term, term, only_inner, only_at, if_neg fun e => ?_, inner_zero_right]
  have x := DFunLike.congr_fun e c
  simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne ck, add_zero] at x
  exact h x

omit [CompleteSpace W] in
/-- Without the interaction the state only turns, because the energies of the wave `k` and of the size make up for each other. -/
theorem burst_turns {e : ℝ} (two : f k = 2) (turns : ∀ (m : ℕ) t, R t (G m) = turn (-(e - 2 * m) * t) • G m) (n : κ →₀ ℕ) (t : ℝ) : law f R t (burst G k n M K) = turn (-(energy f n + e - 2 * M) * t) • burst G k n M K := by
  rw [burst, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term, law_only, turns, energy_add, energy_one, two, Friedmann.only_smul, smul_smul, ← turn_add]
  congr 2
  push_cast
  ring

/-- Atom and wave share one quantum: the atom is up with the amplitude `x`, or it is down with the amplitude `y`, and the wave `l` has the quantum. -/
noncomputable def sharing (Gu Gl : ℕ → W) (k l : κ) (n : κ →₀ ℕ) (M K : ℕ) (x y : ℝ) : Field κ W := (x : ℂ) • burst Gu k n M K + (y : ℂ) • burst Gl k (n + Finsupp.single l 1) M K

/-- **The state of this file.** It is the sum of the two ways in which atom and wave can share one quantum and stay as they are. In the second one the wave `c` has one quantum more. -/
noncomputable def moved (Gu Gl : ℕ → W) (k l c : κ) (n₀ : κ →₀ ℕ) (M K : ℕ) (x y : ℝ) : Field κ W := ((√2 : ℝ) : ℂ)⁻¹ • (sharing Gu Gl k l n₀ M K x y + sharing Gu Gl k l (n₀ + Finsupp.single c 1) M K (-y) x)

omit [Countable κ] [CompleteSpace W] in
theorem only_none (m : κ →₀ ℕ) : (only m (0 : W) : Field κ W) = 0 := by
  have := Friedmann.only_smul m (0 : ℂ) (0 : W)
  rwa [zero_smul, zero_smul] at this

/-- The atom goes down and gives a quantum to the wave. -/
theorem gives_one {g : W →L[ℂ] W} {a : ℝ} {u v : W} (g2 : g u = 0) (g3 : adjoint g u = (a : ℂ) • v) (N : κ → ℕ) (n : κ →₀ ℕ) : glow (fun _ => g) N {l} (only n u) = ((a * root (N l) (n l + 1) : ℝ) : ℂ) • only (n + Finsupp.single l 1) v := by
  have more : (n + Finsupp.single l 1 : κ →₀ ℕ) l = n l + 1 := by rw [Finsupp.add_apply, Finsupp.single_eq_same]
  have gone : beside (κ := κ) g (hand l (only n u)) = 0 := same fun m => by
    classical
    have o := at_smul (0 : ℂ) (0 : Field κ W) m
    rw [zero_smul, zero_smul] at o
    rw [beside_at, hand_at, only_at, o]
    split_ifs
    · exact g2
    · exact map_zero g
  rw [glow_one, dim_only, map_smul, map_smul, gone, smul_zero, zero_add, beside_only, g3, hand_take, put_only, dim_only, more, Friedmann.only_smul, smul_smul, mul_comm, Complex.ofReal_mul]

/-- The atom goes up and takes a quantum out of the wave. -/
theorem takes_one {g : W →L[ℂ] W} {a : ℝ} {u v : W} (g1 : g v = (a : ℂ) • u) (g4 : adjoint g v = 0) (N : κ → ℕ) (n : κ →₀ ℕ) : glow (fun _ => g) N {l} (only (n + Finsupp.single l 1) v) = ((a * root (N l) (n l + 1) : ℝ) : ℂ) • only n u := by
  have h : ∀ (m : κ →₀ ℕ) (w : W), hand l (only (m + Finsupp.single l 1) w) = only m w := fun m w => by rw [hand_take]; exact lower_only (σ := (· + Finsupp.single l 1)) (hσ := add_left_injective _) m w
  have more : (n + Finsupp.single l 1 : κ →₀ ℕ) l = n l + 1 := by rw [Finsupp.add_apply, Finsupp.single_eq_same]
  rw [glow_one, dim_only, map_smul, map_smul, h, beside_only, beside_only, g1, g4, only_none, map_zero, map_zero, add_zero, more, Friedmann.only_smul, smul_smul, mul_comm, Complex.ofReal_mul]

/-- The same for a whole state with a big bang. The strength is the same in all its terms. -/
theorem gives_burst {g : W →L[ℂ] W} {a : ℝ} (kl : k ≠ l) (g2 : ∀ m, g (Gu m) = 0) (g3 : ∀ m, adjoint g (Gu m) = (a : ℂ) • Gl m) (N : κ → ℕ) (n : κ →₀ ℕ) : glow (fun _ => g) N {l} (burst Gu k n M K) = ((a * root (N l) (n l + 1) : ℝ) : ℂ) • burst Gl k (n + Finsupp.single l 1) M K := by
  rw [burst, burst, map_smul, map_sum, smul_comm (((a * root (N l) (n l + 1) : ℝ) : ℂ))]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have nl : (n + Finsupp.single k i : κ →₀ ℕ) l = n l := by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne kl.symm, add_zero]
  rw [term, gives_one (g2 _) (g3 _), nl, term, add_right_comm]

theorem takes_burst {g : W →L[ℂ] W} {a : ℝ} (kl : k ≠ l) (g1 : ∀ m, g (Gl m) = (a : ℂ) • Gu m) (g4 : ∀ m, adjoint g (Gl m) = 0) (N : κ → ℕ) (n : κ →₀ ℕ) : glow (fun _ => g) N {l} (burst Gl k (n + Finsupp.single l 1) M K) = ((a * root (N l) (n l + 1) : ℝ) : ℂ) • burst Gu k n M K := by
  rw [burst, burst, map_smul, map_sum, smul_comm (((a * root (N l) (n l + 1) : ℝ) : ℂ))]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have nl : (n + Finsupp.single k i : κ →₀ ℕ) l = n l := by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne kl.symm, add_zero]
  rw [term, add_right_comm, takes_one (g1 _) (g4 _), nl, term]

theorem glow_three [DecidableEq κ] (g : W →L[ℂ] W) (N : κ → ℕ) (kl : k ≠ l) (cl : c ≠ l) (ck : c ≠ k) : glow (only_l g l) N {k, l, c} = glow (fun _ => g) N {l} := by
  have z : beside (κ := κ) (0 : W →L[ℂ] W) = 0 := ContinuousLinearMap.ext fun x => same fun n => by
    have o := at_smul (0 : ℂ) (0 : Field κ W) n
    rw [zero_smul, zero_smul] at o
    rw [beside_at, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, o]
  rw [glow, glow, Finset.sum_insert (by simp [kl, ck.symm]), Finset.sum_pair cl.symm, Finset.sum_singleton, only_l, only_l, only_l, if_neg kl, if_pos rfl, if_neg cl, z, zero_mul, map_zero, add_zero, zero_add, zero_mul, map_zero, add_zero, add_zero]

variable {p A D B g : W →L[ℂ] W} {C : ℕ} {a e ω : ℝ} {x y : ℝ}

/-- **Each of the two ways stays as it is.** Atom and wave share one quantum with the amplitudes `x` and `y`. The first two equations are the usual ones for two levels that are joined, and `d` is the energy of the whole. -/
theorem sharing_turns (h : Stage R Gu Gl p A D B g C a e ω) {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {N : κ → ℕ} (kl : k ≠ l) (two : f k = 2) (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {l}) (n : κ →₀ ℕ) {d : ℝ}
    (h1 : (energy f n + (e + ω) - 2 * M) * x + a * root (N l) (n l + 1) * y = d * x) (h2 : (energy f n + f l + e - 2 * M) * y + a * root (N l) (n l + 1) * x = d * y) (t : ℝ) : U t (sharing Gu Gl k l n M K x y) = turn (-d * t) • sharing Gu Gl k l n M K x y := by
  refine joined hU (gives_burst kl h.top h.drops N n) (takes_burst kl h.lifts h.bottom N n) (burst_turns two (fun m t => ?_) n) (fun t => ?_) h1 h2 t
  · rw [h.turnsu]
    congr 2
    ring
  · rw [burst_turns two h.turnsl, energy_add, energy_one, Nat.cast_one, one_mul]

/-- **The state never changes.** The atom has the frequency `ω = f l + f c cos (2 θ)`, and `sin (2 θ)` is the strength of the interaction in units of `f c / 2`. -/
theorem moved_still [DecidableEq κ] (h : Stage R Gu Gl p A D B g C a e ω) {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {N : κ → ℕ} (kl : k ≠ l) (cl : c ≠ l) (ck : c ≠ k) (two : f k = 2) (hU : Evolves (law f R) U fun _ => glow (only_l g l) N {k, l, c}) {θ : ℝ} (tune : ω = f l + f c * Real.cos (2 * θ)) (strong : f c * Real.sin (2 * θ) = 2 * (a * root (N l) (n₀ l + 1)))
    (fits : energy f n₀ + e + f l + f c * Real.cos θ ^ 2 = 2 * M) (t : ℝ) : U t (moved Gu Gl k l c n₀ M K (Real.cos θ) (Real.sin θ)) = moved Gu Gl k l c n₀ M K (Real.cos θ) (Real.sin θ) := by
  rw [glow_three g N kl cl ck] at hU
  have nl : (n₀ + Finsupp.single c 1 : κ →₀ ℕ) l = n₀ l := by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne cl.symm, add_zero]
  have en : energy f (n₀ + Finsupp.single c 1) = energy f n₀ + f c := by rw [energy_add, energy_one, Nat.cast_one, one_mul]
  have s2 := Real.sin_two_mul θ
  have c2 := Real.cos_two_mul θ
  have sq := Real.sin_sq_add_cos_sq θ
  have r1 := sharing_turns (M := M) (K := K) (x := Real.cos θ) (y := Real.sin θ) (d := 0) h kl two hU n₀ (by
    rw [tune]; linear_combination Real.cos θ * fits - Real.sin θ / 2 * strong + f c * Real.sin θ / 2 * s2 + f c * Real.cos θ * c2 + f c * Real.cos θ * sq) (by
    linear_combination Real.sin θ * fits - Real.cos θ / 2 * strong + f c * Real.cos θ / 2 * s2) t
  have r2 := sharing_turns (M := M) (K := K) (x := -Real.sin θ) (y := Real.cos θ) (d := 0) h kl two hU (n₀ + Finsupp.single c 1) (by
    rw [tune, nl, en]; linear_combination -Real.sin θ * fits - Real.cos θ / 2 * strong + f c * Real.cos θ / 2 * s2 - f c * Real.sin θ * c2) (by
    rw [nl, en]; linear_combination Real.cos θ * fits + Real.sin θ / 2 * strong - f c * Real.sin θ / 2 * s2 - f c * Real.cos θ * sq) t
  rw [moved, map_smul, map_add, r1, r2]
  simp [turn]

omit [Countable κ] in
/-- **What the parts of the state show, the state shows.** The quantity `X` leaves the level of the atom alone and does not connect different numbers of quanta in the wave `c`. -/
theorem four (h : Stage R Gu Gl p A D B g C a e ω) {X : Field κ W →L[ℂ] Field κ W} (free : X * beside p = beside p * X)
    (fu : ∀ n n' : κ →₀ ℕ, n c ≠ n' c → ⟪burst Gu k n M K, X (burst Gu k n' M K)⟫_ℂ = 0) (fl : ∀ n n' : κ →₀ ℕ, n c ≠ n' c → ⟪burst Gl k n M K, X (burst Gl k n' M K)⟫_ℂ = 0) (x y : ℝ) :
    ⟪moved Gu Gl k l c n₀ M K x y, X (moved Gu Gl k l c n₀ M K x y)⟫_ℂ = (x ^ 2 * ⟪burst Gu k n₀ M K, X (burst Gu k n₀ M K)⟫_ℂ + y ^ 2 * ⟪burst Gu k (n₀ + Finsupp.single c 1) M K, X (burst Gu k (n₀ + Finsupp.single c 1) M K)⟫_ℂ + (y ^ 2 * ⟪burst Gl k (n₀ + Finsupp.single l 1) M K, X (burst Gl k (n₀ + Finsupp.single l 1) M K)⟫_ℂ + x ^ 2 * ⟪burst Gl k (n₀ + Finsupp.single c 1 + Finsupp.single l 1) M K, X (burst Gl k (n₀ + Finsupp.single c 1 + Finsupp.single l 1) M K)⟫_ℂ)) / 2 := by
  have q : conj (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat, one_div]
  have n1 : n₀ c ≠ (n₀ + Finsupp.single c 1 : κ →₀ ℕ) c := by simp
  have n2 : (n₀ + Finsupp.single l 1 : κ →₀ ℕ) c ≠ (n₀ + Finsupp.single c 1 + Finsupp.single l 1 : κ →₀ ℕ) c := by simp
  have ul := fun n n' => (h.parted (κ := κ) (k := k) free n n' M K).1
  have lu := fun n n' => (h.parted (κ := κ) (k := k) free n n' M K).2
  rw [moved, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, q, sharing, sharing]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ul, lu, fu _ _ n1, fu _ _ n1.symm, fl _ _ n2, fl _ _ n2.symm]
  push_cast
  ring

omit [Countable κ] in
/-- The state has the length one. -/
theorem moved_one (h : Stage R Gu Gl p A D B g C a e ω) (ck : c ≠ k) {x y : ℝ} (unit : x ^ 2 + y ^ 2 = 1) (n₀ : κ →₀ ℕ) (M : ℕ) (K0 : K ≠ 0) : ‖moved Gu Gl k l c n₀ M K x y‖ = 1 := by
  have a := four (κ := κ) (k := k) (l := l) (c := c) (n₀ := n₀) (M := M) (K := K) h (X := 1) (by rw [one_mul, mul_one]) (fun n n' d => by rw [ContinuousLinearMap.one_apply]; exact far ck d) (fun n n' d => by rw [ContinuousLinearMap.one_apply]; exact far ck d) x y
  simp only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, Friedmann.burst_one h.hu M K0, Friedmann.burst_one h.hl M K0] at a
  have u : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast unit
  have b : ((‖moved Gu Gl k l c n₀ M K x y‖ : ℝ) : ℂ) ^ 2 = 1 := by
    refine (show ((‖moved Gu Gl k l c n₀ M K x y‖ : ℝ) : ℂ) ^ 2 = _ from a).trans ?_
    norm_num
    linear_combination u
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast b)

omit [Countable κ] in
/-- The mean of the part of the squared size that stays is `E = 2 M + K + 1 / 2`. -/
theorem moved_mean (h : Stage R Gu Gl p A D B g C a e ω) (ck : c ≠ k) {x y : ℝ} (unit : x ^ 2 + y ^ 2 = 1) (K0 : K ≠ 0) (cap : M + K ≤ C) : ⟪moved Gu Gl k l c n₀ M K x y, beside (κ := κ) D (moved Gu Gl k l c n₀ M K x y)⟫_ℂ = ((2 * M + K + 1 / 2 : ℝ) : ℂ) := by
  have uu : ∀ n : κ →₀ ℕ, ⟪burst Gu k n M K, beside (κ := κ) D (burst Gu k n M K)⟫_ℂ = ((2 * M + K + 1 / 2 : ℝ) : ℂ) := fun n => by
    rw [alike (κ := κ) (k := k) (Y := Friedmann.stay Gu C) (fun i hi => by rw [h.staysu _ (by omega), Friedmann.stay_level h.hu (by omega)])]
    exact Friedmann.burst_stay h.hu K0 cap
  have ll : ∀ n : κ →₀ ℕ, ⟪burst Gl k n M K, beside (κ := κ) D (burst Gl k n M K)⟫_ℂ = ((2 * M + K + 1 / 2 : ℝ) : ℂ) := fun n => by
    rw [alike (κ := κ) (k := k) (Y := Friedmann.stay Gl C) (fun i hi => by rw [h.staysl _ (by omega), Friedmann.stay_level h.hl (by omega)])]
    exact Friedmann.burst_stay h.hl K0 cap
  have a := four (κ := κ) (k := k) (l := l) (c := c) (n₀ := n₀) (M := M) (K := K) h (X := beside D) (by rw [← beside_mul, h.pD, beside_mul]) (fun n n' d => by rw [on_burst (G' := fun m => D (Gu m)) fun _ => rfl]; exact far ck d) (fun n n' d => by rw [on_burst (G' := fun m => D (Gl m)) fun _ => rfl]; exact far ck d) x y
  rw [uu, uu, ll, ll] at a
  have u : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast unit
  rw [a]
  linear_combination ((2 * M + K + 1 / 2 : ℝ) : ℂ) * u

/-- What the reversed hand of the wave `k` and a quantity of the rest do with a part of the state does not connect different numbers of quanta in the wave `c`. -/
theorem reach_far (ck : c ≠ k) {n n' : κ →₀ ℕ} (d : n c ≠ n' c) : ⟪burst G k n M K, (adjoint (hand (W := W) k) * beside (κ := κ) A) (burst G k n' M K)⟫_ℂ = 0 := by
  have e : (adjoint (hand (W := W) k) * beside (κ := κ) A) (burst G k n' M K) = burst (fun m => A (G m)) k (n' + Finsupp.single k 1) M K := by
    rw [ContinuousLinearMap.mul_apply, on_burst (G' := fun m => A (G m)) fun _ => rfl, hand_take, put_burst]
  rw [e]
  exact far ck (by rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne ck, add_zero])

theorem burst_reach (hG : Orthonormal ℂ G) (grows : ∀ m < C, A (G m) = (link m : ℂ) • G (m + 1)) (K0 : K ≠ 0) (cap : M + K ≤ C) (n : κ →₀ ℕ) : ∃ r : ℝ, ⟪burst G k n M K, (adjoint (hand (W := W) k) * beside (κ := κ) A) (burst G k n M K)⟫_ℂ = r ∧ 2 * M + K + 1 / 2 - 2 * (2 * M + K + 1 / 2) / K ≤ 2 * r := by
  have e : beside (κ := κ) A (burst G k n M K) = beside (Friedmann.grow G C) (burst G k n M K) := alike (fun i hi => by rw [grows _ (by omega), Friedmann.grow_level hG (by omega)]) n
  rw [ContinuousLinearMap.mul_apply, e]
  exact Friedmann.burst_tied hG K0 cap

/-- **The size is tied to the wave `k`** nearly as strongly as possible. -/
theorem moved_tied (h : Stage R Gu Gl p A D B g C a e ω) (ck : c ≠ k) {x y : ℝ} (unit : x ^ 2 + y ^ 2 = 1) (K0 : K ≠ 0) (cap : M + K ≤ C) : 2 * M + K + 1 / 2 - 2 * (2 * M + K + 1 / 2) / K ≤ 2 * (⟪hand k (moved Gu Gl k l c n₀ M K x y), beside (κ := κ) A (moved Gu Gl k l c n₀ M K x y)⟫_ℂ).re := by
  have uu := fun n => burst_reach (κ := κ) (k := k) (M := M) h.hu h.growsu K0 cap n
  have ll := fun n => burst_reach (κ := κ) (k := k) (M := M) h.hl h.growsl K0 cap n
  have s := four (κ := κ) (k := k) (l := l) (c := c) (n₀ := n₀) (M := M) (K := K) h (h.free h.pA k) (fun _ _ => reach_far ck) (fun _ _ => reach_far ck) x y
  obtain ⟨r1, e1, b1⟩ := uu n₀
  obtain ⟨r2, e2, b2⟩ := uu (n₀ + Finsupp.single c 1)
  obtain ⟨r3, e3, b3⟩ := ll (n₀ + Finsupp.single l 1)
  obtain ⟨r4, e4, b4⟩ := ll (n₀ + Finsupp.single c 1 + Finsupp.single l 1)
  rw [e1, e2, e3, e4, ContinuousLinearMap.mul_apply, adjoint_inner_right] at s
  have r : ⟪hand k (moved Gu Gl k l c n₀ M K x y), beside (κ := κ) A (moved Gu Gl k l c n₀ M K x y)⟫_ℂ = (((x ^ 2 * r1 + y ^ 2 * r2 + (y ^ 2 * r3 + x ^ 2 * r4)) / 2 : ℝ) : ℂ) := by rw [s]; push_cast; ring
  rw [r, Complex.ofReal_re]
  set F : ℝ := 2 * M + K + 1 / 2 - 2 * (2 * M + K + 1 / 2) / K
  have u : F * (x ^ 2 + y ^ 2) = F := by rw [unit, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left b1 (sq_nonneg x), mul_le_mul_of_nonneg_left b2 (sq_nonneg y), mul_le_mul_of_nonneg_left b3 (sq_nonneg y), mul_le_mul_of_nonneg_left b4 (sq_nonneg x)]

omit [Countable κ] in
/-- **In the whole state the chance to find the atom up is one half.** -/
theorem moved_half (h : Stage R Gu Gl p A D B g C a e ω) (ck : c ≠ k) {x y : ℝ} (unit : x ^ 2 + y ^ 2 = 1) (M : ℕ) (K0 : K ≠ 0) : ⟪moved Gu Gl k l c n₀ M K x y, beside (κ := κ) p (moved Gu Gl k l c n₀ M K x y)⟫_ℂ = 1 / 2 := by
  have a := four (κ := κ) (k := k) (l := l) (c := c) (n₀ := n₀) (M := M) (K := K) h (X := beside p) rfl (fun n n' d => by rw [on_burst h.on]; exact far ck d) (fun n n' d => by rw [no_burst h.off, inner_zero_right]) x y
  simp only [on_burst h.on, no_burst h.off, inner_zero_right, inner_self_eq_norm_sq_to_K, Friedmann.burst_one h.hu M K0] at a
  have u : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast unit
  rw [a]
  push_cast
  linear_combination u / 2

omit [Countable κ] in
/-- What the question "is the atom up?" leaves of the state. -/
theorem moved_up (h : Stage R Gu Gl p A D B g C a e ω) (x y : ℝ) : beside (κ := κ) p (moved Gu Gl k l c n₀ M K x y) = ((√2 : ℝ) : ℂ)⁻¹ • ((x : ℂ) • burst Gu k n₀ M K + ((-y : ℝ) : ℂ) • burst Gu k (n₀ + Finsupp.single c 1) M K) := by
  rw [moved, sharing, sharing, map_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, on_burst h.on, on_burst h.on, no_burst h.off, no_burst h.off, smul_zero, smul_zero, add_zero, add_zero]

/-- **The level of the atom is tied to the wave `c`.** The tie is `-(x y) / 2`. -/
theorem moved_joined (h : Stage R Gu Gl p A D B g C a e ω) (ck : c ≠ k) (x y : ℝ) (M : ℕ) (K0 : K ≠ 0) : ⟪moved Gu Gl k l c n₀ M K x y, adjoint (hand (W := W) c) (beside (κ := κ) p (moved Gu Gl k l c n₀ M K x y))⟫_ℂ = ((-(x * y) / 2 : ℝ) : ℂ) := by
  have q : conj (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat, one_div]
  have lu : ∀ n n' : κ →₀ ℕ, ⟪burst Gl k n M K, burst Gu k n' M K⟫_ℂ = 0 := fun n n' => (h.parted (κ := κ) (k := k) (X := 1) (by rw [one_mul, mul_one]) n' n M K).2
  have z1 : ⟪burst Gu k n₀ M K, burst Gu k (n₀ + Finsupp.single c 1) M K⟫_ℂ = 0 := far ck (by simp)
  have z2 : ⟪burst Gu k n₀ M K, burst Gu k (n₀ + Finsupp.single c 1 + Finsupp.single c 1) M K⟫_ℂ = 0 := far ck (by simp; omega)
  have z3 : ⟪burst Gu k (n₀ + Finsupp.single c 1) M K, burst Gu k (n₀ + Finsupp.single c 1 + Finsupp.single c 1) M K⟫_ℂ = 0 := far ck (by simp)
  have o : ⟪burst Gu k (n₀ + Finsupp.single c 1) M K, burst Gu k (n₀ + Finsupp.single c 1) M K⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, Friedmann.burst_one h.hu M K0]; simp
  rw [moved_up h, map_smul, map_add, map_smul, map_smul, hand_take, put_burst, put_burst, moved, inner_smul_left, inner_smul_right, ← mul_assoc, q, sharing, sharing]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, lu, z1, z2, z3, o]
  push_cast
  ring

omit [Countable κ] [CompleteSpace W] in
/-- The patterns that occur in a state with a big bang. -/
theorem burst_occurs (n m : κ →₀ ℕ) (h : burst G k n M K m ≠ 0) : ∃ i < K, m = n + Finsupp.single k i := by
  classical
  by_contra no
  push_neg at no
  refine h ?_
  rw [burst, at_smul, at_sum, Finset.sum_eq_zero fun i hi => ?_, smul_zero]
  rw [term, only_at, if_neg (no i (Finset.mem_range.mp hi))]

omit [Countable κ] [CompleteSpace W] in
/-- The patterns that occur in the state of this file. -/
theorem moved_occurs (x y : ℝ) (m : κ →₀ ℕ) (h : moved Gu Gl k l c n₀ M K x y m ≠ 0) : ∃ i < K, ∃ a ≤ 1, ∃ b ≤ 1, m = n₀ + Finsupp.single c a + Finsupp.single l b + Finsupp.single k i := by
  by_contra no
  have z : ∀ (G : ℕ → W) (n : κ →₀ ℕ) (a b : ℕ), a ≤ 1 → b ≤ 1 → n = n₀ + Finsupp.single c a + Finsupp.single l b → burst G k n M K m = 0 := fun G n a b ha hb hn => by
    by_contra ne
    obtain ⟨i, iK, hi⟩ := burst_occurs n m ne
    exact no ⟨i, iK, a, ha, b, hb, by rw [hi, hn]⟩
  refine h ?_
  rw [moved, sharing, sharing, at_smul, at_add, at_add, at_add, at_smul, at_smul, at_smul, at_smul, z Gu n₀ 0 0 zero_le_one zero_le_one (by simp), z Gl _ 0 1 zero_le_one le_rfl (by simp), z Gu _ 1 0 le_rfl zero_le_one (by simp), z Gl _ 1 1 le_rfl le_rfl rfl]
  simp

/-- The strengths of the three waves are nearly sharp in the state. -/
theorem moved_strengths (h : Stage R Gu Gl p A D B g C a e ω) (kl : k ≠ l) (cl : c ≠ l) (ck : c ≠ k) {x y : ℝ} (unit : x ^ 2 + y ^ 2 = 1) (M : ℕ) (K0 : K ≠ 0) (N : κ → ℕ) {δ : ℝ} (hδ : ∀ j, √(K / N j) ≤ δ) (j : κ) (hj : j = k ∨ j = l ∨ j = c) :
    ‖dim j (N j) (moved Gu Gl k l c n₀ M K x y) - (root (N j) (n₀ j) : ℂ) • moved Gu Gl k l c n₀ M K x y‖ ≤ δ := by
  refine (dim_near _ j (N j) (δ := δ) fun n hn => ?_).trans (by rw [moved_one h ck unit n₀ M K0, mul_one])
  have small : ∀ b : ℕ, b ≤ K → |root (N j) (n₀ j + b) - root (N j) (n₀ j)| ≤ δ := fun b hb => (root_step _ _ _).trans ((Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _))).trans (hδ j))
  have K1 : 1 ≤ K := Nat.pos_of_ne_zero K0
  obtain ⟨i, iK, u, hu, v, hv, rfl⟩ := moved_occurs x y n hn
  rcases hj with rfl | rfl | rfl
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl, Finsupp.single_eq_of_ne ck.symm, add_zero]; exact small i iK.le
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl.symm, Finsupp.single_eq_of_ne cl.symm, add_zero]; exact small v (hv.trans K1)
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne cl, Finsupp.single_eq_of_ne ck, add_zero]; exact small u (hu.trans K1)

/-- If a mixture shows what the state shows for everything that leaves the reversed hands alone, this holds for a reversed hand together with a quantity of the rest. -/
theorem hands_show {s : Finset κ} {J : Type*} [Fintype J] {φ : J → Field κ W} {Φ : Field κ W} {ν : ℝ} (ν0 : 0 ≤ ν) (shows : ∀ X : Field κ W →L[ℂ] Field κ W, (∀ i ∈ s, X * adjoint (hand (W := W) i) = adjoint (hand (W := W) i) * X) → ‖∑ j, ⟪φ j, X (φ j)⟫_ℂ - ⟪Φ, X Φ⟫_ℂ‖ ≤ 2 * ν * ‖X‖) (X : W →L[ℂ] W) (r : κ) :
    ‖∑ j, ⟪φ j, adjoint (hand (W := W) r) (beside X (φ j))⟫_ℂ - ⟪Φ, adjoint (hand (W := W) r) (beside X Φ)⟫_ℂ‖ ≤ 2 * ν * ‖X‖ := by
  have h := shows (adjoint (hand (W := W) r) * beside X) fun i _ => by
    rw [hand_take, hand_take, mul_assoc, (beside_put X _).eq, ← mul_assoc, (put_com _ _).eq, mul_assoc]
  simp only [ContinuousLinearMap.mul_apply] at h
  refine h.trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (by positivity))
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_mul (Counters.hand_less r) (beside_norm X) (beside (κ := κ) X).opNorm_nonneg zero_le_one).trans_eq (one_mul _)

/-- **The size follows the wave `k` in every mixture that shows enough.** -/
theorem moved_follows (h : Stage R Gu Gl p A D B g C a e ω) (ck : c ≠ k) {u v : ℝ} (unit : u ^ 2 + v ^ 2 = 1) (K0 : K ≠ 0) (cap : M + K ≤ C) {Φ : Field κ W} (hΦ : Φ = moved Gu Gl k l c n₀ M K u v) {s : Finset κ} {J : Type*} [Fintype J] {φ : J → Field κ W} {z : J → ℂ} (z1 : ∀ j, ‖z j‖ = 1) (one : ∑ j, ‖φ j‖ ^ 2 = 1) {y ν E : ℝ} (y0 : 0 ≤ y) (ν0 : 0 ≤ ν) (hE : E = 2 * M + K + 1 / 2) (goes : ∑ j, ‖hand k (φ j) - z j • φ j‖ ^ 2 ≤ y ^ 2)
    (shows : ∀ X : Field κ W →L[ℂ] Field κ W, (∀ i ∈ s, X * adjoint (hand (W := W) i) = adjoint (hand (W := W) i) * X) → ‖∑ j, ⟪φ j, X (φ j)⟫_ℂ - ⟪Φ, X Φ⟫_ℂ‖ ≤ 2 * ν * ‖X‖) :
    |∑ j, shown D (φ j) - E| ≤ 2 * ν * (2 * C + 3 / 2) ∧ ∑ j, ‖2 * ⟪φ j, beside A (φ j)⟫_ℂ - z j * (shown D (φ j) : ℂ)‖ ≤ √(2 * (E + 2 * ν * (2 * C + 3 / 2)) * (2 * E / K + 2 * (2 * ν * (C + 2)) + 2 * (y * (C + 2)) + 2 * ν * (2 * C + 3 / 2))) := by
  have alone : ‖∑ j, ⟪φ j, beside D (φ j)⟫_ℂ - ⟪Φ, beside D Φ⟫_ℂ‖ ≤ 2 * ν * ‖D‖ :=
    (shows (beside D) fun i _ => by rw [hand_take]; exact (beside_put D _).eq).trans (mul_le_mul_of_nonneg_left (beside_norm D) (by positivity))
  have meanD : |∑ j, shown D (φ j) - E| ≤ 2 * ν * (2 * C + 3 / 2) := by
    have s := alone.trans (mul_le_mul_of_nonneg_left h.normD (by positivity))
    rw [hΦ, moved_mean h ck unit K0 cap] at s
    have r := (Complex.abs_re_le_norm _).trans s
    rwa [Complex.sub_re, Complex.re_sum, Complex.ofReal_re, ← hE] at r
  have bothA := (hands_show ν0 shows A k).trans (mul_le_mul_of_nonneg_left h.normA (by positivity))
  simp only [adjoint_inner_right] at bothA
  exact ⟨meanD, locked (κ := κ) (lift h.leA) z1 one y0 h.normA goes bothA (F := E) (e := 2 * E / K) meanD (by rw [hE, hΦ]; exact moved_tied h ck unit K0 cap)⟩

/-- **The histories of this state, with all errors.** `L` is a number of steps, `η` is at least every `√(1 / N j)`, and `√(K / N j) ≤ δ`. With `ν = 2 T G L η` the waves are sharp up to `y = 2 / √L + 2 ν`. -/
theorem moved_histories [DecidableEq κ] (h : Stage R Gu Gl p A D B g C a e ω) {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {N : κ → ℕ} (kl : k ≠ l) (cl : c ≠ l) (ck : c ≠ k) (two : f k = 2) (K0 : K ≠ 0) (cap : M + K ≤ C) (hU : Evolves (law f R) U fun _ => glow (only_l g l) N {k, l, c}) {u v : ℝ} (unit : u ^ 2 + v ^ 2 = 1) {Φ : Field κ W} (hΦ : Φ = moved Gu Gl k l c n₀ M K u v) (rest : ∀ t, U t Φ = Φ)
    {L : ℕ} (hL : L ≠ 0) {η T : ℝ} (hη : ∀ j, √(1 / N j) ≤ η) (T0 : 0 ≤ T) {δ : ℝ} (hδ : ∀ j, √(K / N j) ≤ δ) {F ν y z E : ℝ} (hF : ‖g‖ ≤ F) (hν : ν = T * (F * (2 * (L * η)))) (hy : y = 2 / √L + 2 * ν) (hz : z = δ + L * η + 2 * ν) (hE : E = 2 * M + K + 1 / 2) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ X : Field κ W →L[ℂ] Field κ W, (∀ i, i = k ∨ i = l ∨ i = c → X * adjoint (hand (W := W) i) = adjoint (hand (W := W) i) * X) → ‖∑ j, ⟪U t (χ j), X (U t (χ j))⟫_ℂ - ⟪Φ, X Φ⟫_ℂ‖ ≤ 2 * ν * ‖X‖) ∧
      (∀ i, i = k ∨ i = l ∨ i = c → ∑ j, ‖hand i (U t (χ j)) - (w j i * turn (-f i * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      |∑ j, shown D (U t (χ j)) - E| ≤ 2 * ν * (2 * C + 3 / 2) ∧
      ∑ j, ‖2 * ⟪U t (χ j), beside A (U t (χ j))⟫_ℂ - w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)‖ ≤ √(2 * (E + 2 * ν * (2 * C + 3 / 2)) * (2 * E / K + 2 * (2 * ν * (C + 2)) + 2 * (y * (C + 2)) + 2 * ν * (2 * C + 3 / 2))) ∧
      ‖∑ j, ⟪U t (χ j), adjoint (hand (W := W) c) (beside p (U t (χ j)))⟫_ℂ - ((-(u * v) / 2 : ℝ) : ℂ)‖ ≤ 2 * ν * ‖p‖ ∧
      ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive (only_l g l) (fun k => -f k) {k, l, c} fun i => root (N i) (n₀ i) * w j i)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * (2 * F * (y + z))) ^ 2 := by
  have n0 : 0 ≤ η := (Real.sqrt_nonneg _).trans (hη k)
  have d0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans (hδ k)
  have F0 : 0 ≤ F := (norm_nonneg _).trans hF
  have ν0 : 0 ≤ ν := by rw [hν]; positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have sumG : ∑ j ∈ {k, l, c}, ‖only_l g l j‖ ≤ F := by
    rw [Finset.sum_insert (by simp [kl, ck.symm]), Finset.sum_pair cl.symm, only_l, only_l, only_l, if_neg kl, if_pos rfl, if_neg cl, norm_zero, zero_add, add_zero]
    exact hF
  have one : ‖Φ‖ = 1 := by rw [hΦ]; exact moved_one h ck unit n₀ M K0
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := sharp_light (only_l g l) N {k, l, c} hU one (fun t => ⟨1, by rw [one_smul]; exact rest t⟩) hL (fun j _ => hη j) n0 T0 (ρ := fun j => root (N j) (n₀ j)) (fun j => abs_le.mpr ⟨by linarith [root_nonneg (N j) (n₀ j)], root_le_one _ _⟩) d0 (fun j hj => by rw [hΦ]; exact moved_strengths h kl cl ck unit M K0 N hδ j (by simpa using hj)) sumG hν hy hz
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨goes, -, shows, force⟩ := all t t0 tT
  have len : ∑ j, ‖U t (χ j)‖ ^ 2 = 1 := by simpa only [LinearIsometryEquiv.norm_map] using sum
  have turned : ∀ j, ‖w j k * turn (-2 * t)‖ = 1 := fun j => by rw [norm_mul, w1, turn_norm, one_mul]
  have gk := goes k (by simp)
  rw [two] at gk
  obtain ⟨s1, s2⟩ := moved_follows h ck unit K0 cap hΦ turned len y0 ν0 hE gk shows
  have s3 := hands_show ν0 shows p c
  have s4 : ⟪Φ, adjoint (hand (W := W) c) (beside p Φ)⟫_ℂ = ((-(u * v) / 2 : ℝ) : ℂ) := by rw [hΦ]; exact moved_joined h ck u v M K0
  rw [s4] at s3
  exact ⟨fun X hX => shows X fun i hi => hX i (by simpa using hi), fun i hi => goes i (by simpa using hi), s1, s2, s3, force⟩

end state

#print axioms joined
#print axioms put_burst
#print axioms far
#print axioms burst_turns
#print axioms only_none
#print axioms gives_one
#print axioms takes_one
#print axioms gives_burst
#print axioms takes_burst
#print axioms glow_three
#print axioms sharing_turns
#print axioms moved_still
#print axioms four
#print axioms moved_one
#print axioms moved_mean
#print axioms reach_far
#print axioms burst_reach
#print axioms moved_tied
#print axioms moved_half
#print axioms moved_up
#print axioms moved_joined
#print axioms burst_occurs
#print axioms moved_occurs
#print axioms moved_strengths
#print axioms hands_show
#print axioms moved_follows
#print axioms moved_histories
end Twoways
