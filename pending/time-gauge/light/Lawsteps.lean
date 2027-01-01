import Threeways

/- **What a state without time says about every other law that fits it.** `Φ` is a state that the energy of an atom with two levels and light takes to zero (`Lit`), and `A` is another law of the same form (`Law`), with the energy `does A`. Apply the true energy to what `does A` makes of `Φ`. Since the true energy takes `Φ` to zero, only the parts are left that come from the order of the two energies (`turns`). Test this with a quantity `mix u` of the atom and with up to one quantum more or less. Because the atom has two levels, the two orders of `mix u` and of each part add up to a number (`num_part`), so the quantities of the atom drop out. What remains is an inequality for numbers alone (`near`): a sum over the parts is small if `does A` takes `Φ` nearly to zero and single quanta are weak. -/
namespace Lawsteps
open Filter Topology ContinuousLinearMap Fieldrules Threeways
open scoped InnerProductSpace ComplexConjugate

variable {κ W V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The number `l` for the wave `k` and zero for the others. -/
def lone (k : κ) (l : ℝ) : κ → ℝ := fun i => if i = k then l else 0

/-- **A law for an atom with two levels in light**: the rates `g` of the waves, the energy `m` of the atom, and for each wave `k` the quantity `D k` of the atom that acts on it. -/
structure Law (κ : Type*) where
  g : κ → ℝ
  m : Fin 3 → ℝ
  D : κ → Fin 3 → ℝ

/-- The energy of the law `A`, minus the number `c`, applied to `v`. Single quanta have the strength `l`. -/
noncomputable def does (G : Rules κ W V) (S : Ways W) (A : Law κ) (l c : ℝ) (v : V) : V :=
  G.count A.g v + G.on (S.mix A.m) v + ∑ k, G.on (S.mix (A.D k)) (wave G (lone k l) (lone k l) v) - (c : ℂ) • v

/-- **A state without time with strong light in every wave.** Single quanta have the strength `l`. The atom has the energy `mix η` and acts on the wave `k` by `l * ρ k` times `mix δ`. -/
structure Lit (G : Rules κ W V) (S : Ways W) (f ρ : κ → ℝ) (η δ : Fin 3 → ℝ) (K m : ℝ) where
  l : ℝ
  E : ℝ
  Φ : V
  l0 : 0 < l
  l1 : l ≤ 1
  one : ‖Φ‖ = 1
  solves : whole G f (S.mix η) (S.mix δ) (fun k => l * ρ k) E Φ = 0
  few : ∀ k, l * ‖G.out k Φ‖ ≤ K
  few' : ∀ k, l * ‖G.into k Φ‖ ≤ K
  oo : ∀ i k, l ^ 2 * ‖G.out i (G.out k Φ)‖ ≤ K
  io : ∀ i k, l ^ 2 * ‖G.into i (G.out k Φ)‖ ≤ K
  oi : ∀ i k, l ^ 2 * ‖G.out i (G.into k Φ)‖ ≤ K
  ii : ∀ i k, l ^ 2 * ‖G.into i (G.into k Φ)‖ ≤ K
  low : ∀ k, m ≤ l * ‖G.out k Φ‖
  low' : ∀ k, m ≤ l * ‖G.into k Φ‖

variable {G : Rules κ W V} {S : Ways W} {f ρ : κ → ℝ} {η δ : Fin 3 → ℝ} {K m : ℝ}

section bounds
variable (s : Lit G S f ρ η δ K m)

omit [Fintype κ] in
theorem lone_le (k : κ) {l : ℝ} (l0 : 0 ≤ l) (i : κ) : |lone k l i| ≤ l := by
  unfold lone
  split
  · rw [abs_of_nonneg l0]
  · rw [abs_zero]; exact l0

theorem wave_lone (k : κ) (a b l : ℝ) (v : V) : wave G (fun i => a * lone k l i) (fun i => b * lone k l i) v = (a : ℂ) • (l : ℂ) • G.out k v + (b : ℂ) • (l : ℂ) • G.into k v := by
  rw [wave_at, Finset.sum_eq_single k (fun i _ ne => by simp [lone, ne]) (fun no => absurd (Finset.mem_univ k) no)]
  simp only [lone, if_true]
  push_cast
  module

theorem small_one {P : ℝ} {p q : κ → ℝ} (hp : ∀ k, |p k| ≤ s.l * P) (hq : ∀ k, |q k| ≤ s.l * P) (P0 : 0 ≤ P) : ‖wave G p q s.Φ‖ ≤ Fintype.card κ * (2 * (P * K)) := by
  refine (wave_le G p q s.Φ).trans ((Finset.sum_le_card_nsmul Finset.univ _ (2 * (P * K)) fun k _ => ?_).trans (by rw [nsmul_eq_mul, Finset.card_univ]))
  have a := mul_le_mul_of_nonneg_right (hp k) (norm_nonneg (G.out k s.Φ))
  have b := mul_le_mul_of_nonneg_right (hq k) (norm_nonneg (G.into k s.Φ))
  have a' := mul_le_mul_of_nonneg_left (s.few k) P0
  have b' := mul_le_mul_of_nonneg_left (s.few' k) P0
  nlinarith

theorem small_two {P Q : ℝ} {p q p' q' : κ → ℝ} (hp : ∀ k, |p k| ≤ s.l * P) (hq : ∀ k, |q k| ≤ s.l * P) (hp' : ∀ k, |p' k| ≤ s.l * Q) (hq' : ∀ k, |q' k| ≤ s.l * Q) (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) : ‖wave G p' q' (wave G p q s.Φ)‖ ≤ Fintype.card κ * (Fintype.card κ * (4 * (Q * P * K))) := by
  have l0 := s.l0.le
  have inner : ∀ (T : V →ₗ[ℂ] V), (∀ k, s.l ^ 2 * ‖T (G.out k s.Φ)‖ ≤ K) → (∀ k, s.l ^ 2 * ‖T (G.into k s.Φ)‖ ≤ K) → s.l * ‖T (wave G p q s.Φ)‖ ≤ Fintype.card κ * (2 * (P * K)) := fun T h1 h2 => by
    rw [wave_at, map_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) l0).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (2 * (P * K)) fun k _ => ?_).trans (by rw [nsmul_eq_mul, Finset.card_univ])
    rw [map_add, map_smul, map_smul]
    have a := norm_add_le ((p k : ℂ) • T (G.out k s.Φ)) ((q k : ℂ) • T (G.into k s.Φ))
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at a
    have b := mul_le_mul_of_nonneg_right (hp k) (norm_nonneg (T (G.out k s.Φ)))
    have c := mul_le_mul_of_nonneg_right (hq k) (norm_nonneg (T (G.into k s.Φ)))
    have b' := mul_le_mul_of_nonneg_left (h1 k) P0
    have c' := mul_le_mul_of_nonneg_left (h2 k) P0
    have d := mul_le_mul_of_nonneg_left (a.trans (add_le_add b c)) l0
    nlinarith
  refine (wave_le G p' q' _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (Fintype.card κ * (4 * (Q * P * K))) fun k _ => ?_).trans (by rw [nsmul_eq_mul, Finset.card_univ]))
  have a := mul_le_mul_of_nonneg_right (hp' k) (norm_nonneg (G.out k (wave G p q s.Φ)))
  have b := mul_le_mul_of_nonneg_right (hq' k) (norm_nonneg (G.into k (wave G p q s.Φ)))
  have a' := mul_le_mul_of_nonneg_left (inner (G.out k) (s.oo k) (s.oi k)) Q0
  have b' := mul_le_mul_of_nonneg_left (inner (G.into k) (s.io k) (s.ii k)) Q0
  nlinarith

end bounds

/-- A sum over the waves and a number: the questions that the state is tested with. -/
noncomputable def lin (G : Rules κ W V) (p q : κ → ℝ) (b : ℝ) : V →ₗ[ℂ] V := wave G p q + (b : ℂ) • LinearMap.id

theorem lin_at (p q : κ → ℝ) (b : ℝ) (v : V) : lin G p q b v = wave G p q v + (b : ℂ) • v := rfl

theorem lin_star (p q : κ → ℝ) (b : ℝ) (u v : V) : ⟪lin G p q b u, v⟫_ℂ = ⟪u, lin G q p b v⟫_ℂ := by
  rw [lin_at, lin_at, inner_add_left, inner_add_right, wave_star, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem on_lin (B : W →L[ℂ] W) (p q : κ → ℝ) (b : ℝ) (v : V) : G.on B (lin G p q b v) = lin G p q b (G.on B v) := by
  rw [lin_at, lin_at, map_add, map_smul, on_wave]

/-- **The energy acts on a tested state only as much as a fixed number says**, however weak single quanta are. -/
theorem bounded (B : W →L[ℂ] W) (K0 : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Lit G S f ρ η δ K m) (p q : κ → ℝ) (b : ℝ), (∀ k, |p k| ≤ s.l) → (∀ k, |q k| ≤ s.l) → |b| ≤ 1 → ‖whole G f (S.mix η) (S.mix δ) (fun k => s.l * ρ k) s.E (G.on B (lin G p q b s.Φ))‖ ≤ C := by
  set h := S.mix η
  set d := S.mix δ
  set n : ℝ := (Fintype.card κ : ℝ)
  set F := ∑ k, |f k|
  set R := ∑ k, |ρ k|
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have F0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf : ∀ k, |f k| ≤ F := fun k => Finset.single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have hR : ∀ k, |ρ k| ≤ R := fun k => Finset.single_le_sum (f := fun k => |ρ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  refine ⟨‖h * B - B * h‖ * (n * (2 * (1 * K))) + ‖B‖ * (n * (2 * (F * K))) + ‖d * B - B * d‖ * (n * (n * (4 * (R * 1 * K)))) + (n * (2 * R)) * ‖B * d‖ + (‖h * B - B * h‖ + ‖d * B - B * d‖ * (n * (2 * (R * K)))), by positivity, fun s p q b hp hq hb => ?_⟩
  have l0 := s.l0.le
  have p1 : ∀ k, |p k| ≤ s.l * 1 := fun k => by rw [mul_one]; exact hp k
  have q1 : ∀ k, |q k| ≤ s.l * 1 := fun k => by rw [mul_one]; exact hq k
  have pf : ∀ k, |-f k * p k| ≤ s.l * F := fun k => by
    rw [abs_mul, abs_neg, mul_comm]
    exact mul_le_mul (hp k) (hf k) (abs_nonneg _) l0
  have qf : ∀ k, |f k * q k| ≤ s.l * F := fun k => by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hq k) (hf k) (abs_nonneg _) l0
  have r1 : ∀ k, |s.l * ρ k| ≤ s.l * R := fun k => by
    rw [abs_mul, abs_of_nonneg l0]
    exact mul_le_mul_of_nonneg_left (hR k) l0
  have sum : ‖((∑ k, (s.l * ρ k * q k - s.l * ρ k * p k) : ℝ) : ℂ)‖ ≤ n * (2 * R) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (2 * R) fun k _ => ?_).trans (by rw [nsmul_eq_mul, Finset.card_univ]))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul (s.l * ρ k) (p k)]
    have a : |s.l * ρ k| ≤ R := (r1 k).trans (mul_le_of_le_one_left R0 s.l1)
    have b1 := mul_le_mul a ((hq k).trans s.l1) (abs_nonneg _) R0
    have b2 := mul_le_mul a ((hp k).trans s.l1) (abs_nonneg _) R0
    linarith
  have zero := s.solves
  have a := whole_on_wave (G := G) (f := f) (h := h) (d := d) (r := fun k => s.l * ρ k) (E := s.E) B p q s.Φ
  rw [zero, map_zero, map_zero, zero_add] at a
  have c := whole_on (G := G) (f := f) (h := h) (d := d) (r := fun k => s.l * ρ k) (E := s.E) B s.Φ
  rw [zero, map_zero, zero_add] at c
  have a' : ‖whole G f h d (fun k => s.l * ρ k) s.E (G.on B (wave G p q s.Φ))‖ ≤ ‖h * B - B * h‖ * (n * (2 * (1 * K))) + ‖B‖ * (n * (2 * (F * K))) + ‖d * B - B * d‖ * (n * (n * (4 * (R * 1 * K)))) + (n * (2 * R)) * ‖B * d‖ := by
    rw [a]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · exact (G.on_le _ _).trans (mul_le_mul_of_nonneg_left (small_one s p1 q1 zero_le_one) (norm_nonneg _))
    · exact (G.on_le _ _).trans (mul_le_mul_of_nonneg_left (small_one s pf qf F0) (norm_nonneg _))
    · exact (G.on_le _ _).trans (mul_le_mul_of_nonneg_left (small_two s p1 q1 r1 r1 zero_le_one R0) (norm_nonneg _))
    · rw [norm_smul]
      refine mul_le_mul sum ((G.on_le _ _).trans (by rw [s.one, mul_one])) (norm_nonneg _) (by positivity)
  have c' : ‖whole G f h d (fun k => s.l * ρ k) s.E (G.on B s.Φ)‖ ≤ ‖h * B - B * h‖ + ‖d * B - B * d‖ * (n * (2 * (R * K))) := by
    rw [c]
    refine (norm_add_le _ _).trans (add_le_add ((G.on_le _ _).trans (by rw [s.one, mul_one])) ?_)
    exact (G.on_le _ _).trans (mul_le_mul_of_nonneg_left (small_one s r1 r1 R0) (norm_nonneg _))
  rw [lin_at, map_add, map_smul, map_add, map_smul]
  refine (norm_add_le _ _).trans (add_le_add a' ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans c'

/-- **Tested against what the energy makes of a small vector, the state shows nothing.** -/
theorem tested (B : W →L[ℂ] W) (K0 : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Lit G S f ρ η δ K m) (p q : κ → ℝ) (b : ℝ), (∀ k, |p k| ≤ s.l) → (∀ k, |q k| ≤ s.l) → |b| ≤ 1 → ∀ r : V, ‖⟪G.on B (lin G p q b s.Φ), whole G f (S.mix η) (S.mix δ) (fun k => s.l * ρ k) s.E r⟫_ℂ‖ ≤ C * ‖r‖ := by
  obtain ⟨C, C0, h⟩ := bounded (G := G) (S := S) (f := f) (ρ := ρ) (η := η) (δ := δ) (m := m) B K0
  refine ⟨C, C0, fun s p q b hp hq hb r => ?_⟩
  rw [← whole_sym (mix_star S η) (mix_star S δ)]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h s p q b hp hq hb) (norm_nonneg _))

/-- **More rules**: what the true states of light and matter also obey. -/
structure More (G : Rules κ W V) : Prop where
  scale : ∀ (c : ℂ) (B : W →L[ℂ] W) (v : V), G.on (c • B) v = c • G.on B v
  unit : ∀ v : V, G.on 1 v = v
  mixed : ∀ (a b : ℝ) (g g' : κ → ℝ) (v : V), G.count (fun k => a * g k + b * g' k) v = (a : ℂ) • G.count g v + (b : ℂ) • G.count g' v

omit [Fintype κ] in
/-- **To change the order.** `w` is a sum over the waves that is the same or the opposite if it changes sides, and the quantity `Y` of the matter is the opposite or the same. Then the order of the test and of `w` matters only by what they do to the state in the two orders. -/
theorem swap (M : More G) {t t' w : V →ₗ[ℂ] V} {Y u : W →L[ℂ] W} {ε : ℝ} (e1 : ε * ε = 1) (ht : ∀ a b, ⟪t a, b⟫_ℂ = ⟪a, t' b⟫_ℂ) (hw : ∀ a b, ⟪w a, b⟫_ℂ = (ε : ℂ) * ⟪a, w b⟫_ℂ) (hY : adjoint Y = -(ε : ℂ) • Y) (ct : ∀ B v, G.on B (t' v) = t' (G.on B v)) (cw : ∀ B v, G.on B (w v) = w (G.on B v)) (v : V) :
    ⟪t v, G.on Y (G.on u (w v))⟫_ℂ + ⟪G.on Y (w v), G.on u (t' v)⟫_ℂ = ⟪v, G.on (Y * u) (t' (w v) - w (t' v))⟫_ℂ := by
  have a : ⟪t v, G.on Y (G.on u (w v))⟫_ℂ = ⟪v, G.on (Y * u) (t' (w v))⟫_ℂ := by rw [← G.on_mul, ht, ct]
  have y' : ∀ x z, ⟪G.on Y x, z⟫_ℂ = -(ε : ℂ) * ⟪x, G.on Y z⟫_ℂ := fun x z => by
    have := G.on_star (adjoint Y) x z
    rw [adjoint_adjoint, hY, M.scale, inner_smul_right] at this
    exact this
  have b : ⟪G.on Y (w v), G.on u (t' v)⟫_ℂ = -⟪v, G.on (Y * u) (w (t' v))⟫_ℂ := by
    rw [y', hw, ← G.on_mul, ← cw, ← mul_assoc, neg_mul, ← Complex.ofReal_mul, e1]
    simp
  rw [a, b, map_sub, inner_sub_right]
  ring

/-- **The parts of what the energy makes of another law.** First the quantities of the matter. -/
noncomputable def part (S : Ways W) (η δ : Fin 3 → ℝ) (A : Law κ) : Fin 3 ⊕ κ × Fin 3 → W →L[ℂ] W
  | .inl 0 => S.mix δ
  | .inl 1 => (2 * Complex.I) • S.mix (cross η A.m)
  | .inl 2 => (2 * Complex.I) • S.mix (cross δ A.m)
  | .inr (k, 0) => (2 * Complex.I) • S.mix (cross η (A.D k))
  | .inr (k, 1) => S.mix (A.D k)
  | .inr (k, 2) => (2 * Complex.I) • S.mix (cross δ (A.D k))

/-- The sums over the waves that belong to them. -/
noncomputable def side (G : Rules κ W V) (f ρ : κ → ℝ) (A : Law κ) (l : ℝ) : Fin 3 ⊕ κ × Fin 3 → V →ₗ[ℂ] V
  | .inl 0 => wave G (fun k => A.g k * (l * ρ k)) (fun k => -(A.g k * (l * ρ k)))
  | .inl 1 => LinearMap.id
  | .inl 2 => wave G (fun k => l * ρ k) (fun k => l * ρ k)
  | .inr (k, 0) => wave G (lone k l) (lone k l)
  | .inr (k, 1) => wave G (fun i => -f i * lone k l i) (fun i => f i * lone k l i)
  | .inr (k, 2) => wave G (fun k => l * ρ k) (fun k => l * ρ k) ∘ₗ wave G (lone k l) (lone k l)

/-- Whether a part is the same or the opposite if it changes sides. -/
def face : Fin 3 ⊕ κ × Fin 3 → ℝ
  | .inl 0 => -1
  | .inl 1 => 1
  | .inl 2 => 1
  | .inr (_, 0) => 1
  | .inr (_, 1) => -1
  | .inr (_, 2) => 1

/-- **What the energy makes of another law**, in a state without time. -/
theorem turns (A : Law κ) (c : ℝ) (s : Lit G S f ρ η δ K m) :
    whole G f (S.mix η) (S.mix δ) (fun k => s.l * ρ k) s.E (does G S A s.l c s.Φ) = ∑ j, G.on (part S η δ A j) (side G f ρ A s.l j s.Φ) := by
  have zero := s.solves
  have e1 := whole_count (G := G) (f := f) (h := S.mix η) (d := S.mix δ) (r := fun k => s.l * ρ k) (E := s.E) A.g s.Φ
  have e2 := whole_on (G := G) (f := f) (h := S.mix η) (d := S.mix δ) (r := fun k => s.l * ρ k) (E := s.E) (S.mix A.m) s.Φ
  have e3 := fun k => whole_on_wave (G := G) (f := f) (h := S.mix η) (d := S.mix δ) (r := fun k => s.l * ρ k) (E := s.E) (S.mix (A.D k)) (lone k s.l) (lone k s.l) s.Φ
  simp only [zero, map_zero, zero_add, sub_self, Finset.sum_const_zero, Complex.ofReal_zero, zero_smul, add_zero, mix_apart] at e1 e2 e3
  rw [does, map_sub, map_add, map_add, map_sum, map_smul, zero, smul_zero, sub_zero, e1, e2, Finset.sum_congr rfl fun k _ => e3 k, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, part, side, LinearMap.id_apply, LinearMap.comp_apply]
  rw [← add_assoc]

theorem twice_star (v : Fin 3 → ℝ) : adjoint ((2 * Complex.I) • S.mix v) = -((1 : ℝ) : ℂ) • (2 * Complex.I) • S.mix v := by
  rw [LinearIsometryEquiv.map_smulₛₗ, mix_star, map_mul, Complex.conj_I, smul_smul, Complex.conj_ofNat]
  congr 1
  push_cast
  ring

omit [Fintype κ] [DecidableEq κ] in
theorem part_star (A : Law κ) : ∀ j, adjoint (part S η δ A j) = -(face j : ℂ) • part S η δ A j
  | .inl 0 => by simp [part, face, mix_star]
  | .inl 1 => twice_star _
  | .inl 2 => twice_star _
  | .inr (_, 0) => twice_star _
  | .inr (_, 1) => by simp [part, face, mix_star]
  | .inr (_, 2) => twice_star _

omit [Fintype κ] [DecidableEq κ] in
theorem face_one : ∀ j : Fin 3 ⊕ κ × Fin 3, face j * face j = 1
  | .inl 0 => by simp [face]
  | .inl 1 => by simp [face]
  | .inl 2 => by simp [face]
  | .inr (_, 0) => by simp [face]
  | .inr (_, 1) => by simp [face]
  | .inr (_, 2) => by simp [face]

theorem wave_same (p : κ → ℝ) (a b : V) : ⟪wave G p p a, b⟫_ℂ = ((1 : ℝ) : ℂ) * ⟪a, wave G p p b⟫_ℂ := by rw [wave_star]; simp

theorem wave_other {p q : κ → ℝ} (e : q = fun k => -p k) (a b : V) : ⟪wave G p q a, b⟫_ℂ = ((-1 : ℝ) : ℂ) * ⟪a, wave G p q b⟫_ℂ := by
  rw [wave_star, ← inner_smul_right, ← wave_smul]
  subst e
  congr 3
  · funext k; ring
  · funext k; ring

theorem side_star (A : Law κ) (l : ℝ) (a b : V) : ∀ j, ⟪side G f ρ A l j a, b⟫_ℂ = (face j : ℂ) * ⟪a, side G f ρ A l j b⟫_ℂ
  | .inl 0 => wave_other rfl a b
  | .inl 1 => by simp [side, face]
  | .inl 2 => wave_same _ a b
  | .inr (_, 0) => wave_same _ a b
  | .inr (_, 1) => wave_other (funext fun _ => by ring) a b
  | .inr (k, 2) => by
    have c := wave_wave G (fun k => l * ρ k) (fun k => l * ρ k) (lone k l) (lone k l) b
    simp only [sub_self, Finset.sum_const_zero, Complex.ofReal_zero, zero_smul, add_zero] at c
    show ⟪wave G _ _ (wave G _ _ a), b⟫_ℂ = ((1 : ℝ) : ℂ) * ⟪a, wave G _ _ (wave G _ _ b)⟫_ℂ
    rw [wave_star, wave_star, c]
    simp

theorem on_side (A : Law κ) (l : ℝ) (B : W →L[ℂ] W) (v : V) : ∀ j, G.on B (side G f ρ A l j v) = side G f ρ A l j (G.on B v)
  | .inl 0 => on_wave G B _ _ v
  | .inl 1 => rfl
  | .inl 2 => on_wave G B _ _ v
  | .inr (_, 0) => on_wave G B _ _ v
  | .inr (_, 1) => on_wave G B _ _ v
  | .inr (_, 2) => by
    show G.on B (wave G _ _ (wave G _ _ v)) = wave G _ _ (wave G _ _ (G.on B v))
    rw [on_wave, on_wave]

/-- **The size of a law**: all its numbers are at most one. Rates count only together with the strength of their wave. -/
structure Small (ρ : κ → ℝ) (A : Law κ) : Prop where
  rate : ∀ k, |A.g k * ρ k| ≤ 1
  own : ∀ i, |A.m i| ≤ 1
  acts : ∀ k i, |A.D k i| ≤ 1

omit [Fintype κ] [DecidableEq κ] in
theorem mix_le {B : ℝ} {v : Fin 3 → ℝ} (h : ∀ i, |v i| ≤ B) : ‖S.mix v‖ ≤ B * (‖S.s 0‖ + ‖S.s 1‖ + ‖S.s 2‖) := by
  have a : ∀ i, ‖(v i : ℂ) • S.s i‖ ≤ B * ‖S.s i‖ := fun i => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (a 0) (a 1))) (a 2)).trans (le_of_eq (by ring)))

theorem cross_le {B : ℝ} {u v : Fin 3 → ℝ} (hu : ∀ i, |u i| ≤ B) (hv : ∀ i, |v i| ≤ 1) : ∀ i, |cross u v i| ≤ 2 * B := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hu 0)
  have k : ∀ i j i' j', |u i * v j - u i' * v j'| ≤ 2 * B := fun i j i' j' => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul (hu i) (hv j) (abs_nonneg _) B0
    have b := mul_le_mul (hu i') (hv j') (abs_nonneg _) B0
    linarith
  intro i
  fin_cases i
  · exact k 1 2 2 1
  · exact k 2 0 0 2
  · exact k 0 1 1 0

omit [Fintype κ] [DecidableEq κ] in
/-- The quantities in the parts are bounded, for all laws with numbers up to one. -/
theorem part_le (S : Ways W) (η δ : Fin 3 → ℝ) (ρ : κ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Law κ), Small ρ A → ∀ j, ‖part S η δ A j‖ ≤ C := by
  set N := |η 0| + |η 1| + |η 2| + (|δ 0| + |δ 1| + |δ 2|) + 1 with hN
  set M := ‖S.s 0‖ + ‖S.s 1‖ + ‖S.s 2‖ with hM
  have M0 : 0 ≤ M := by positivity
  have N1 : 1 ≤ N := by have : 0 ≤ |η 0| + |η 1| + |η 2| + (|δ 0| + |δ 1| + |δ 2|) := by positivity
                        linarith
  have a0 := abs_nonneg (η 0); have a1 := abs_nonneg (η 1); have a2 := abs_nonneg (η 2)
  have b0 := abs_nonneg (δ 0); have b1 := abs_nonneg (δ 1); have b2 := abs_nonneg (δ 2)
  have hη : ∀ i, |η i| ≤ N := fun i => match i with
    | 0 => by linarith
    | 1 => by linarith
    | 2 => by linarith
  have hδ : ∀ i, |δ i| ≤ N := fun i => match i with
    | 0 => by linarith
    | 1 => by linarith
    | 2 => by linarith
  have two : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
  have t : ∀ {u v : Fin 3 → ℝ}, (∀ i, |u i| ≤ N) → (∀ i, |v i| ≤ 1) → ‖(2 * Complex.I) • S.mix (cross u v)‖ ≤ 4 * N * M := fun hu hv => by
    rw [norm_smul, two]
    have := mix_le (S := S) (cross_le hu hv)
    rw [← hM] at this
    linarith
  have o : ∀ {v : Fin 3 → ℝ}, (∀ i, |v i| ≤ N) → ‖S.mix v‖ ≤ 4 * N * M := fun hv => by
    have := mix_le (S := S) hv
    rw [← hM] at this
    have n : 0 ≤ N * M := by positivity
    linarith
  refine ⟨4 * N * M, by positivity, fun A h j => ?_⟩
  exact match j with
  | .inl 0 => o hδ
  | .inl 1 => t hη h.own
  | .inl 2 => t hδ h.own
  | .inr (k, 0) => t hη (h.acts k)
  | .inr (k, 1) => o fun i => (h.acts k i).trans N1
  | .inr (k, 2) => t hδ (h.acts k)

/-- Two sums over the waves commute up to a small number. -/
theorem nearly {P Q l : ℝ} {p q p' q' : κ → ℝ} (hp : ∀ k, |p k| ≤ l * P) (hq : ∀ k, |q k| ≤ l * P) (hp' : ∀ k, |p' k| ≤ l * Q) (hq' : ∀ k, |q' k| ≤ l * Q) (l0 : 0 ≤ l) (P0 : 0 ≤ P) :
    ∃ x : ℝ, |x| ≤ l ^ 2 * (Fintype.card κ * (2 * (P * Q))) ∧ ∀ v : V, wave G p q (wave G p' q' v) = wave G p' q' (wave G p q v) + (x : ℂ) • v := by
  refine ⟨∑ k, (p k * q' k - q k * p' k), ?_, wave_wave G p q p' q'⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (l ^ 2 * (2 * (P * Q))) fun k _ => ?_).trans (by rw [nsmul_eq_mul, Finset.card_univ]; exact le_of_eq (by ring)))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a := mul_le_mul (hp k) (hq' k) (abs_nonneg _) (mul_nonneg l0 P0)
  have b := mul_le_mul (hq k) (hp' k) (abs_nonneg _) (mul_nonneg l0 P0)
  linarith

/-- **The order of a test and a part hardly matters**, if single quanta are weak. -/
theorem order (K0 : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Lit G S f ρ η δ K m) (A : Law κ), Small ρ A → ∀ (p q : κ → ℝ) (b : ℝ), (∀ k, |p k| ≤ s.l) → (∀ k, |q k| ≤ s.l) → ∀ j, ‖lin G q p b (side G f ρ A s.l j s.Φ) - side G f ρ A s.l j (lin G q p b s.Φ)‖ ≤ C * s.l := by
  set n : ℝ := (Fintype.card κ : ℝ)
  set F := ∑ k, |f k|
  set R := ∑ k, |ρ k|
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have F0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf : ∀ k, |f k| ≤ F := fun k => Finset.single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have hR : ∀ k, |ρ k| ≤ R := fun k => Finset.single_le_sum (f := fun k => |ρ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  set Q := 1 + F + R with hQ
  have Q0 : 0 ≤ Q := by positivity
  set C := n * (2 * (1 * Q)) with hC
  have C0 : 0 ≤ C := by positivity
  refine ⟨C + (C * (n * (2 * (1 * K))) + C * (n * (2 * (R * K)))), by positivity, fun s A h p q b hp hq j => ?_⟩
  have l0 := s.l0.le
  have sq : s.l ^ 2 ≤ s.l := by nlinarith [s.l1]
  have p1 : ∀ k, |p k| ≤ s.l * 1 := fun k => by rw [mul_one]; exact hp k
  have q1 : ∀ k, |q k| ≤ s.l * 1 := fun k => by rw [mul_one]; exact hq k
  have up : ∀ {x y : ℝ}, x ≤ s.l * y → y ≤ Q → x ≤ s.l * Q := fun hx hy => hx.trans (mul_le_mul_of_nonneg_left hy l0)
  have rQ : ∀ k, |s.l * ρ k| ≤ s.l * R := fun k => by
    rw [abs_mul, abs_of_nonneg l0]
    exact mul_le_mul_of_nonneg_left (hR k) l0
  have one_ : ∀ k i : κ, |lone k s.l i| ≤ s.l * 1 := fun k i => by rw [mul_one]; exact lone_le k l0 i
  have gQ : ∀ k, |A.g k * (s.l * ρ k)| ≤ s.l * 1 := fun k => by
    rw [show A.g k * (s.l * ρ k) = s.l * (A.g k * ρ k) by ring, abs_mul, abs_of_nonneg l0]
    exact mul_le_mul_of_nonneg_left (h.rate k) l0
  have fQ : ∀ k i : κ, |f i * lone k s.l i| ≤ s.l * F := fun k i => by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (lone_le k l0 i) (hf i) (abs_nonneg _) l0
  have q_1 : 1 ≤ Q := by linarith
  have q_F : F ≤ Q := by linarith
  have q_R : R ≤ Q := by linarith
  have more : 0 ≤ C * (n * (2 * (1 * K))) + C * (n * (2 * (R * K))) := by positivity
  have drop : ∀ T : V →ₗ[ℂ] V, lin G q p b (T s.Φ) - T (lin G q p b s.Φ) = wave G q p (T s.Φ) - T (wave G q p s.Φ) := fun T => by
    rw [lin_at, lin_at, map_add, map_smul]
    abel
  have single : ∀ {p' q' : κ → ℝ}, (∀ k, |p' k| ≤ s.l * Q) → (∀ k, |q' k| ≤ s.l * Q) → ‖wave G q p (wave G p' q' s.Φ) - wave G p' q' (wave G q p s.Φ)‖ ≤ (C + (C * (n * (2 * (1 * K))) + C * (n * (2 * (R * K))))) * s.l := fun hp' hq' => by
    obtain ⟨x, hx, e⟩ := nearly (G := G) q1 p1 hp' hq' l0 zero_le_one
    rw [e, add_sub_cancel_left, norm_smul, s.one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [← hC] at hx
    have a := mul_le_mul_of_nonneg_right sq C0
    have b := mul_nonneg more l0
    linarith
  rw [drop]
  exact match j with
  | .inl 0 => single (fun k => up (gQ k) q_1) (fun k => by rw [abs_neg]; exact up (gQ k) q_1)
  | .inl 1 => by
    show ‖wave G q p s.Φ - wave G q p s.Φ‖ ≤ _
    rw [sub_self, norm_zero]
    positivity
  | .inl 2 => single (fun k => up (rQ k) q_R) (fun k => up (rQ k) q_R)
  | .inr (k, 0) => single (fun i => up (one_ k i) q_1) (fun i => up (one_ k i) q_1)
  | .inr (k, 1) => single (fun i => by rw [neg_mul, abs_neg]; exact up (fQ k i) q_F) (fun i => up (fQ k i) q_F)
  | .inr (k, 2) => by
    obtain ⟨x, hx, e⟩ := nearly (G := G) q1 p1 (fun i => up (rQ i) q_R) (fun i => up (rQ i) q_R) l0 zero_le_one
    obtain ⟨y, hy, e'⟩ := nearly (G := G) q1 p1 (fun i => up (one_ k i) q_1) (fun i => up (one_ k i) q_1) l0 zero_le_one
    show ‖wave G q p (wave G _ _ (wave G _ _ s.Φ)) - wave G _ _ (wave G _ _ (wave G q p s.Φ))‖ ≤ _
    have n1 := small_one s (one_ k) (one_ k) zero_le_one
    have n2 := small_one s rQ rQ R0
    rw [e, e', map_add, map_smul, show ∀ a b c : V, a + b + c - a = c + b from fun a b c => by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [← hC] at hx hy
    have sC := mul_le_mul_of_nonneg_right sq C0
    have a := mul_le_mul (hx.trans sC) n1 (norm_nonneg _) (by positivity)
    have b := mul_le_mul (hy.trans sC) n2 (norm_nonneg _) (by positivity)
    have c := mul_nonneg C0 l0
    linarith

/-- The number that a part gives together with the quantity `mix u` of the matter, in both orders. -/
noncomputable def num (u η δ : Fin 3 → ℝ) (A : Law κ) : Fin 3 ⊕ κ × Fin 3 → ℂ
  | .inl 0 => 2 * dot u δ
  | .inl 1 => 2 * Complex.I * (2 * dot u (cross η A.m))
  | .inl 2 => 2 * Complex.I * (2 * dot u (cross δ A.m))
  | .inr (k, 0) => 2 * Complex.I * (2 * dot u (cross η (A.D k)))
  | .inr (k, 1) => 2 * dot u (A.D k)
  | .inr (k, 2) => 2 * Complex.I * (2 * dot u (cross δ (A.D k)))

omit [Fintype κ] [DecidableEq κ] in
theorem num_twice (u v : Fin 3 → ℝ) : S.mix u * ((2 * Complex.I) • S.mix v) + ((2 * Complex.I) • S.mix v) * S.mix u = (2 * Complex.I * (2 * dot u v)) • (1 : W →L[ℂ] W) := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, both, smul_smul]

omit [Fintype κ] [DecidableEq κ] in
theorem num_part (u : Fin 3 → ℝ) (A : Law κ) : ∀ j, S.mix u * part S η δ A j + part S η δ A j * S.mix u = num u η δ A j • (1 : W →L[ℂ] W)
  | .inl 0 => both S u δ
  | .inl 1 => num_twice _ _
  | .inl 2 => num_twice _ _
  | .inr (_, 0) => num_twice _ _
  | .inr (_, 1) => both S _ _
  | .inr (_, 2) => num_twice _ _

/-- **The numbers show nothing either**, if the other law nearly fits the state and single quanta are weak. -/
theorem near (M : More G) (K0 : 0 ≤ K) (u : Fin 3 → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Lit G S f ρ η δ K m) (A : Law κ), Small ρ A → ∀ (c : ℝ) (p q : κ → ℝ) (b : ℝ), (∀ k, |p k| ≤ s.l) → (∀ k, |q k| ≤ s.l) → |b| ≤ 1 →
    ‖⟪lin G p q b s.Φ, ∑ j, num u η δ A j • side G f ρ A s.l j s.Φ⟫_ℂ‖ ≤ C * (‖does G S A s.l c s.Φ‖ + s.l) := by
  obtain ⟨C₁, C₁0, test⟩ := tested (G := G) (S := S) (f := f) (ρ := ρ) (η := η) (δ := δ) (m := m) (S.mix u) K0
  obtain ⟨C₂, C₂0, parts⟩ := part_le S η δ ρ
  obtain ⟨C₃, C₃0, ord⟩ := order (G := G) (S := S) (f := f) (ρ := ρ) (η := η) (δ := δ) (m := m) K0
  set n : ℝ := (Fintype.card (Fin 3 ⊕ κ × Fin 3) : ℝ)
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨2 * C₁ + n * (C₂ * ‖S.mix u‖ * C₃), by positivity, fun s A h c p q b hp hq hb => ?_⟩
  have l0 := s.l0.le
  set r := does G S A s.l c s.Φ
  set F := whole G f (S.mix η) (S.mix δ) (fun k => s.l * ρ k) s.E r with hF
  have e : F = ∑ j, G.on (part S η δ A j) (side G f ρ A s.l j s.Φ) := turns A c s
  have all : ∑ j, num u η δ A j • side G f ρ A s.l j s.Φ = G.on (S.mix u) F + ∑ j, G.on (part S η δ A j) (G.on (S.mix u) (side G f ρ A s.l j s.Φ)) := by
    rw [e, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← G.on_mul, ← G.on_mul, ← G.on_add, num_part, M.scale, M.unit]
  have each : ∀ j, ⟪lin G p q b s.Φ, G.on (part S η δ A j) (G.on (S.mix u) (side G f ρ A s.l j s.Φ))⟫_ℂ + ⟪G.on (part S η δ A j) (side G f ρ A s.l j s.Φ), G.on (S.mix u) (lin G q p b s.Φ)⟫_ℂ = ⟪s.Φ, G.on (part S η δ A j * S.mix u) (lin G q p b (side G f ρ A s.l j s.Φ) - side G f ρ A s.l j (lin G q p b s.Φ))⟫_ℂ := fun j =>
    swap M (face_one j) (lin_star p q b) (fun a b => side_star A s.l a b j) (part_star A j) (fun B v => on_lin B q p b v) (fun B v => on_side A s.l B v j) s.Φ
  have sum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3 ⊕ κ × Fin 3)) = Finset.univ) fun j _ => each j
  rw [Finset.sum_add_distrib, ← inner_sum, ← sum_inner, ← e] at sum
  have first : ‖⟪lin G p q b s.Φ, G.on (S.mix u) F⟫_ℂ‖ ≤ C₁ * ‖r‖ := by
    rw [← on_sym (mix_star S u)]
    exact test s p q b hp hq hb r
  have second : ‖⟪F, G.on (S.mix u) (lin G q p b s.Φ)⟫_ℂ‖ ≤ C₁ * ‖r‖ := by
    rw [norm_inner_symm]
    exact test s q p b hq hp hb r
  have third : ‖∑ j, ⟪s.Φ, G.on (part S η δ A j * S.mix u) (lin G q p b (side G f ρ A s.l j s.Φ) - side G f ρ A s.l j (lin G q p b s.Φ))⟫_ℂ‖ ≤ n * (C₂ * ‖S.mix u‖ * C₃) * s.l := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (C₂ * ‖S.mix u‖ * (C₃ * s.l)) fun j _ => ?_).trans (by rw [nsmul_eq_mul, Finset.card_univ]; exact le_of_eq (by ring)))
    refine (norm_inner_le_norm _ _).trans ?_
    rw [s.one, one_mul]
    refine (G.on_le _ _).trans (mul_le_mul ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (parts A h j) (norm_nonneg _))) (ord s A h p q b hp hq j) (norm_nonneg _) (by positivity))
  rw [all, inner_add_right, eq_sub_of_add_eq sum]
  have t := norm_add_le ⟪lin G p q b s.Φ, G.on (S.mix u) F⟫_ℂ (∑ j, ⟪s.Φ, G.on (part S η δ A j * S.mix u) (lin G q p b (side G f ρ A s.l j s.Φ) - side G f ρ A s.l j (lin G q p b s.Φ))⟫_ℂ - ⟪F, G.on (S.mix u) (lin G q p b s.Φ)⟫_ℂ)
  have t' := norm_sub_le (∑ j, ⟪s.Φ, G.on (part S η δ A j * S.mix u) (lin G q p b (side G f ρ A s.l j s.Φ) - side G f ρ A s.l j (lin G q p b s.Φ))⟫_ℂ) ⟪F, G.on (S.mix u) (lin G q p b s.Φ)⟫_ℂ
  have x1 : 0 ≤ n * (C₂ * ‖S.mix u‖ * C₃) * ‖r‖ := by positivity
  have x2 : 0 ≤ C₁ * s.l := by positivity
  linarith

#print axioms lone_le
#print axioms wave_lone
#print axioms small_one
#print axioms small_two
#print axioms lin_at
#print axioms lin_star
#print axioms on_lin
#print axioms bounded
#print axioms tested
#print axioms swap
#print axioms turns
#print axioms twice_star
#print axioms part_star
#print axioms face_one
#print axioms wave_same
#print axioms wave_other
#print axioms side_star
#print axioms on_side
#print axioms mix_le
#print axioms cross_le
#print axioms part_le
#print axioms nearly
#print axioms order
#print axioms num_twice
#print axioms num_part
#print axioms near
end Lawsteps
