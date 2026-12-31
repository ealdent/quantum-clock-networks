import Halfway
import Outflow
import Instants

/- **A hole that obeys all assumptions, from beginning to end.** The hole has `2 ^ k²` states with the energy `k`. So its entropy is exactly `4πGk²` with `4πG = log 2`, as for a black hole. The total energy is `N`. The radiation with the energy `k` has as many states as the hole has lost: `2 ^ (N² - (N - k)²)`. Then every stage of the evaporation has the same chance. All assumptions of the pages before hold, for every size, and the time is really there. -/
namespace Worked
open scoped ComplexConjugate Matrix
open Nearly Ownclock Shell Radiates Halfway

/-- The states of a part that has `f k` states with the energy `k`, for `k` up to `N`. -/
abbrev Levels (f : ℕ → ℕ) (N : ℕ) := Σ k : Fin (N + 1), Fin (f k)

/-- Their energies. -/
def height {f : ℕ → ℕ} {N : ℕ} (x : Levels f N) : ℝ := ((x.1 : ℕ) : ℝ)

/-- The number of states of the hole with the energy `k`. -/
abbrev dark (k : ℕ) : ℕ := 2 ^ k ^ 2

/-- The number of states of the radiation with the energy `k`. -/
abbrev bright (N k : ℕ) : ℕ := 2 ^ (N ^ 2 - (N - k) ^ 2)

theorem sum_levels (f : ℕ → ℕ) (N : ℕ) (g : ℕ → ℝ) : ∑ x : Levels f N, g x.1 = ∑ k : Fin (N + 1), (f k : ℝ) * g k := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ∑ _y : Fin (f k), g k = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem holes_eq (f g : ℕ → ℕ) {K N : ℕ} (le : K ≤ N) (x : Levels f K) : holes height (height (f := g) (N := N)) N x = g (N - x.1) := by
  have hx : (x.1 : ℕ) ≤ N := (Nat.lt_succ_iff.mp x.1.isLt).trans le
  have c : ∀ k : Fin (N + 1), ((((x.1 : ℕ) : ℝ) + ((k : ℕ) : ℝ)) = N) ↔ k = ⟨N - x.1, by omega⟩ := fun k => by
    rw [Fin.ext_iff]
    constructor
    · intro h
      have : (x.1 : ℕ) + k = N := by exact_mod_cast h
      simp only
      omega
    · intro h
      simp only at h
      have : (x.1 : ℕ) + k = N := by omega
      exact_mod_cast this
  rw [holes, Finset.card_filter, Fintype.sum_sigma]
  simp only [height, c]
  simp

theorem rays_eq (f : ℕ → ℕ) {N : ℕ} (x : Levels f N) : rays height x = f x.1 := by
  rw [rays, Finset.card_filter, Fintype.sum_sigma]
  simp only [height, Nat.cast_inj, ← Fin.ext_iff]
  simp

theorem split {N k : ℕ} : bright N k * dark (N - k) = 2 ^ N ^ 2 := by
  rw [← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le N k) 2)]

/-- All stages together: `K + 1` stages with `2 ^ N²` pairs each. -/
theorem all {K N : ℕ} (le : K ≤ N) : ∑ x : Levels (bright N) K, (holes height (height (f := dark) (N := N)) N x : ℝ) = (K + 1) * 2 ^ N ^ 2 := by
  simp only [holes_eq _ _ le]
  rw [sum_levels (bright N) K fun k => (dark (N - k) : ℝ)]
  calc _ = ∑ _k : Fin (K + 1), (2 : ℝ) ^ N ^ 2 := Finset.sum_congr rfl fun k _ => by exact_mod_cast split (N := N) (k := k)
    _ = _ := by simp

/-- The state of the hole and its radiation, with an energy of the radiation up to `K`. All pairs with the total energy `N` have the same chance. -/
noncomputable abbrev hawk (K N : ℕ) (s : Levels (bright N) K × Levels dark N → ℤˣ) : Matrix (Levels (bright N) K) (Levels dark N) ℂ := equal height height N s

/-- **The moments are completely different.** There are `K + 1` outside times such that no two of the moments have anything in common. This holds for every choice of signs. -/
theorem dial {K N : ℕ} (le : K ≤ N) (s : Levels (bright N) K × Levels dark N → ℤˣ) {i j : ℕ} (hi : i < K + 1) (hj : j < K + 1) (ne : i ≠ j) :
    common height (hawk K N s) (2 * Real.pi * i / (K + 1)) (2 * Real.pi * j / (K + 1)) = 0 := by
  have p := Instants.mark_prim (K := K + 1) (Nat.succ_ne_zero K)
  set ζ : ℂ := Complex.exp ((2 * Real.pi * i / (K + 1) - 2 * Real.pi * j / (K + 1) : ℝ) * Complex.I) with hζ
  have z : ζ = Instants.mark (K + 1) ^ i * (Instants.mark (K + 1) ^ j)⁻¹ := by
    rw [Instants.mark, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add, hζ]
    congr 1
    push_cast
    ring
  have m0 : Instants.mark (K + 1) ≠ 0 := Complex.exp_ne_zero _
  have z1 : ζ ≠ 1 := fun h => ne (p.pow_inj hi hj (by rwa [z, mul_inv_eq_one₀ (pow_ne_zero _ m0)] at h))
  have zK : ζ ^ (K + 1) = 1 := by rw [z, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul, p.pow_eq_one]; simp
  rw [overlap]
  have term : ∀ x : Levels (bright N) K, (chance (hawk K N s) x : ℂ) * Complex.exp ((height x * (2 * Real.pi * i / (K + 1) - 2 * Real.pi * j / (K + 1)) : ℝ) * Complex.I) = (((K + 1) * 2 ^ N ^ 2 : ℝ) : ℂ)⁻¹ * ((dark (N - x.1) : ℕ) * ζ ^ (x.1 : ℕ)) := fun x => by
    rw [chances, level_sq, all le, holes_eq _ _ le, hζ, ← Complex.exp_nat_mul, height]
    push_cast
    rw [mul_assoc]
    congr 3
    ring
  rw [Finset.sum_congr rfl fun x _ => term x, ← Finset.mul_sum, Fintype.sum_sigma]
  have inner : ∀ k : Fin (K + 1), ∑ _x : Fin (bright N k), ((dark (N - k) : ℕ) : ℂ) * ζ ^ (k : ℕ) = 2 ^ N ^ 2 * ζ ^ (k : ℕ) := fun k => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1
    exact_mod_cast split (N := N) (k := k)
  rw [Finset.sum_congr rfl fun k _ => inner k, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range fun k => ζ ^ k, Instants.around z1 zK, mul_zero, mul_zero]

/-- **As long as little has been radiated.** For all but a share `δ` of the choices of signs, the own time `t` of the radiation is the outside time `2 log 2 * N * t`, which is `8πGM * t`. By `dial` the state passes through `K + 1` completely different moments in the outside time `2π`, that is in the own time `π / (log 2 * N)`. In this time the second error is at most `π K² / N`, and the first one is tiny if `K` is smaller than about `0.29 * N`. -/
theorem black {K N : ℕ} (le : K ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    Most δ fun s => ∀ V p, Weighs (hawk K N s * (hawk K N s)ᴴ) V p → ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧
      size (own V p t * hawk K N s - c • (out height (2 * Real.log 2 * N * t) * hawk K N s)) ≤ |t| * (√(2 ^ N ^ 2 / (δ * 2 ^ (2 * (N - K) ^ 2))) + Real.log 2 * K ^ 2) := by
  have pi := Real.pi_pos.ne'
  have some_ : 0 < ∑ x : Levels (bright N) K, (holes height (height (f := dark) (N := N)) N x : ℝ) := by rw [all le]; positivity
  have L : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨B, hB, good⟩ := hole (height (f := bright N) (N := K)) (height (f := dark) (N := N)) (N : ℝ) (G := Real.log 2 / (4 * Real.pi)) (m := 0) (g := 0) (div_nonneg L (by positivity)) hδ some_ (fun x _ => by
      have hx : (x.1 : ℕ) ≤ N := (Nat.lt_succ_iff.mp x.1.isLt).trans le
      rw [holes_eq _ _ le, height]
      push_cast
      rw [Real.log_pow]
      push_cast [Nat.cast_sub hx]
      rw [show ((N : ℝ) - x.1) ^ 2 * Real.log 2 - (0 + 4 * Real.pi * (Real.log 2 / (4 * Real.pi)) * ((N : ℝ) - x.1) ^ 2) = 0 by field_simp; ring, abs_zero])
  refine ⟨B, hB, fun s hs V p w t => ?_⟩
  obtain ⟨c, c1, h⟩ := good s hs V p w t
  refine ⟨c, c1, ?_⟩
  rw [show 8 * Real.pi * (Real.log 2 / (4 * Real.pi)) * N * t = 2 * Real.log 2 * N * t by field_simp; ring] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)) (abs_nonneg t))
  · rw [all le]
    simp only [rays_eq]
    rw [sum_levels (bright N) K fun k => (bright N k : ℝ)]
    have top : (bright N K : ℝ) * 2 ^ (N - K) ^ 2 = 2 ^ N ^ 2 := by exact_mod_cast split (N := N) (k := K)
    have mono : ∀ k : Fin (K + 1), (bright N k : ℝ) * bright N k ≤ (bright N K : ℝ) * bright N K := fun k => by
      have : bright N k ≤ bright N K := Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.lt_succ_iff.mp k.isLt) N) 2) _)
      have : (bright N k : ℝ) ≤ bright N K := by exact_mod_cast this
      gcongr
    calc _ ≤ ((K + 1) * ((bright N K : ℝ) * bright N K)) / (δ * ((K + 1) * 2 ^ N ^ 2)) := by
          gcongr
          exact (Finset.sum_le_sum fun k _ => mono k).trans_eq (by simp)
      _ = _ := by
          rw [← top, two_mul, pow_add]
          have : (bright N K : ℝ) ≠ 0 := by positivity
          field_simp
  · rw [square, div_le_iff₀ some_, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (Nat.cast_nonneg _)
    have hx : (height x) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.lt_succ_iff.mp x.1.isLt)) 2
    rw [zero_add, mul_div_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left hx L

/-- **After more than half, with one temperature.** The radiation has `2 ^ (k + 1)` states with the energy `k`, and the hole has one state for each energy. All assumptions of `Halfway.turned` hold. For all but a share `δ` of the choices of signs, the own time `t` of the radiation is the outside time `-log 2 * t`. -/
theorem around (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Most δ fun s : Levels (fun k => 2 ^ (k + 1)) N × Levels (fun _ => 1) N → ℤˣ => ∀ V p, Weighs (equal height height N s * (equal height height N s)ᴴ) V p → ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧
      size (own V p t * equal height height N s - c • (out height (-Real.log 2 * t) * equal height height N s)) ≤ |t| * √((N + 1) / (δ * 2 ^ (N + 1))) := by
  have h1 : ∀ x : Levels (fun k => 2 ^ (k + 1)) N, holes height (height (f := fun _ => 1) (N := N)) N x = 1 := fun x => holes_eq _ (fun _ => 1) le_rfl x
  have big : (2 : ℝ) ^ (N + 1) ≤ ∑ x : Levels (fun k => 2 ^ (k + 1)) N, (holes height (height (f := fun _ => 1) (N := N)) N x : ℝ) := by
    simp only [h1, Nat.cast_one]
    rw [sum_levels (fun k => 2 ^ (k + 1)) N fun _ => 1]
    exact (Finset.single_le_sum (f := fun k : Fin (N + 1) => ((2 ^ ((k : ℕ) + 1) : ℕ) : ℝ) * 1) (fun k _ => by positivity) (Finset.mem_univ (Fin.last N))).trans_eq' (by simp)
  obtain ⟨B, hB, good⟩ := turned (height (f := fun k => 2 ^ (k + 1)) (N := N)) (height (f := fun _ => 1) (N := N)) (N : ℝ) (β := Real.log 2) (m := Real.log 2) (g := fun _ => 0) hδ (lt_of_lt_of_le (by positivity) big)
    (fun x => by rw [h1, rays_eq]; exact Nat.one_lt_two_pow (Nat.succ_ne_zero _)) fun x => by
      rw [rays_eq, height]
      push_cast
      rw [Real.log_pow]
      push_cast
      exact le_of_eq (abs_eq_zero.mpr (by ring))
  refine ⟨B, hB, fun s hs V p w t => ?_⟩
  obtain ⟨c, c1, h⟩ := good s hs V p w t
  refine ⟨c, c1, h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t))⟩
  have z : square (height (f := fun k => 2 ^ (k + 1)) (N := N)) (height (f := fun _ => 1) (N := N)) N (fun _ => 0) = 0 := by simp [square]
  rw [z, Real.sqrt_zero, add_zero]
  refine Real.sqrt_le_sqrt ?_
  simp only [rays_eq]
  rw [sum_levels (fun _ => 1) N fun _ => ((1 : ℕ) : ℝ)]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left big hδ.le)).trans_eq ?_
  simp

/-- Different powers of one half add up to at most two. -/
theorem halves (S : Finset ℕ) {g : ℕ → ℕ} (inj : Set.InjOn g S) : ∑ x ∈ S, (1 / 2 : ℝ) ^ g x ≤ 2 := by
  rw [← Finset.sum_image (f := fun n => (1 / 2 : ℝ) ^ n) inj]
  obtain ⟨m, hm⟩ := (S.image g).exists_nat_subset_range
  exact (Finset.sum_le_sum_of_subset_of_nonneg hm fun _ _ _ => by positivity).trans (sum_geometric_two_le m)

/-- **From the beginning to the end.** Now the state contains all stages, from the hole with all the energy `N` to no hole at all, and each one has the same chance. For all but a share `δ` of the choices of signs, the own energy of the radiation with the energy `k` is `-log 2 * max ((N - k)²) (N² - (N - k)²)`, up to a constant. It grows until the hole has lost half of its entropy, and then it falls. The error goes to zero for large holes. -/
theorem evaporation (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Most δ fun s => ∀ V p, Weighs (hawk N N s * (hawk N N s)ᴴ) V p → ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧
      size (own V p t * hawk N N s - c • (out (fun x => -(Real.log 2 * max (((N - x.1 : ℕ) : ℝ) ^ 2) ((N : ℝ) ^ 2 - ((N - x.1 : ℕ) : ℝ) ^ 2))) t * hawk N N s)) ≤ |t| * √(4 / (δ * (N + 1))) := by
  have D : (0 : ℝ) < (N + 1) * 2 ^ N ^ 2 := by positivity
  have some_ : 0 < ∑ x : Levels (bright N) N, (holes height (height (f := dark) (N := N)) N x : ℝ) := by rw [all le_rfl]; exact D
  have l : ∀ y, level (height (f := bright N) (N := N)) (height (f := dark) (N := N)) N y ^ 2 = ((N + 1) * 2 ^ N ^ 2 : ℝ)⁻¹ := fun y => by rw [level, inv_pow, Real.sq_sqrt some_.le, all le_rfl]
  obtain ⟨B, hB, good⟩ := whole (height (f := bright N) (N := N)) (height (f := dark) (N := N)) (N : ℝ) (level height (height (f := dark) (N := N)) N) hδ
  refine ⟨B, hB, fun s hs V p w t => ?_⟩
  have a := good s hs V p w t
  have sq : ∀ k : ℕ, (N - k) ^ 2 ≤ N ^ 2 := fun k => Nat.pow_le_pow_left (Nat.sub_le N k) 2
  have b := compare (e := fun x : Levels (bright N) N => -(Real.log 2 * max (((N - x.1 : ℕ) : ℝ) ^ 2) ((N : ℝ) ^ 2 - ((N - x.1 : ℕ) : ℝ) ^ 2))) (C := hawk N N s) (g := fun _ => 0) (β := 1) (m := -Real.log ((N + 1) * 2 ^ N ^ 2))
    (σ := fun x => level height (height (f := dark) (N := N)) N (height x) ^ 2 * max (holes height (height (f := dark) (N := N)) N x : ℝ) (rays height x)) (fun x h _ => by
      have m : max ((2 : ℝ) ^ (N - (x.1 : ℕ)) ^ 2) (2 ^ (N ^ 2 - (N - (x.1 : ℕ)) ^ 2)) = 2 ^ max ((N - (x.1 : ℕ)) ^ 2) (N ^ 2 - (N - (x.1 : ℕ)) ^ 2) := ((pow_right_mono₀ (one_le_two : (1 : ℝ) ≤ 2)).map_max).symm
      beta_reduce
      rw [l, holes_eq _ _ le_rfl, rays_eq]
      push_cast
      rw [m, Real.log_mul (inv_ne_zero D.ne') (by positivity), Real.log_inv, Real.log_pow, Nat.cast_max, Nat.cast_sub (sq _)]
      push_cast
      refine le_of_eq (abs_eq_zero.mpr ?_)
      ring) t
  refine ⟨Complex.exp ((t * -Real.log ((N + 1) * 2 ^ N ^ 2) : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  simp only [one_mul, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, Real.sqrt_zero] at b
  refine (size_le _ _ _).trans ((add_le_add a b).trans ?_)
  rw [add_zero]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg t)
  have pw : ∀ {u v : ℕ} (_ : u ≤ v), (2 : ℝ) ^ u * (2 ^ v)⁻¹ = (1 / 2) ^ (v - u) := fun {u v} h => by
    rw [one_div, inv_pow, ← Nat.sub_add_cancel h, pow_add, Nat.add_sub_cancel]
    have : (2 : ℝ) ^ u ≠ 0 := by positivity
    field_simp
  have first : ∑ x ∈ Finset.univ.filter (fun x : Levels (bright N) N => rays height x ≤ holes height (height (f := dark) (N := N)) N x), level (height (f := bright N) (N := N)) (height (f := dark) (N := N)) N (height x) ^ 2 * (rays height x : ℝ) ≤ 2 / (N + 1) := by
    simp only [l, rays_eq, holes_eq _ _ le_rfl]
    rw [Finset.sum_filter, sum_levels (bright N) N fun k => if bright N k ≤ dark (N - k) then ((N + 1) * 2 ^ N ^ 2 : ℝ)⁻¹ * (bright N k : ℕ) else 0, Fin.sum_univ_eq_sum_range fun k => (bright N k : ℝ) * if bright N k ≤ dark (N - k) then ((N + 1) * 2 ^ N ^ 2 : ℝ)⁻¹ * (bright N k : ℕ) else 0, ← Finset.sum_range_reflect]
    calc _ = ∑ x ∈ (Finset.range (N + 1)).filter (fun x => N ^ 2 ≤ 2 * x ^ 2), (N + 1 : ℝ)⁻¹ * (1 / 2) ^ (2 * x ^ 2 - N ^ 2) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx' : x ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          have q := Nat.pow_le_pow_left hx' 2
          rw [show N + 1 - 1 - x = N - x by omega, bright, dark, show N - (N - x) = x by omega]
          have iff : 2 ^ (N ^ 2 - x ^ 2) ≤ 2 ^ x ^ 2 ↔ N ^ 2 ≤ 2 * x ^ 2 := by rw [Nat.pow_le_pow_iff_right one_lt_two]; omega
          simp only [iff]
          split_ifs with g
          · push_cast
            rw [mul_inv, show 2 * x ^ 2 - N ^ 2 = N ^ 2 - 2 * (N ^ 2 - x ^ 2) by omega, ← pw (by omega), two_mul (N ^ 2 - x ^ 2), pow_add]
            ring
          · rw [mul_zero]
      _ ≤ (N + 1 : ℝ)⁻¹ * 2 := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (halves _ fun x hx y hy h => ?_) (by positivity)
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
          simp only at h
          have : x ^ 2 = y ^ 2 := by omega
          exact Nat.pow_left_injective two_ne_zero this
      _ = _ := by rw [mul_comm, div_eq_mul_inv]
  have last : ∑ h ∈ Finset.univ.filter (fun h : Levels dark N => rays height h < holes height (height (f := bright N) (N := N)) N h), level (height (f := bright N) (N := N)) (height (f := dark) (N := N)) N (N - height h) ^ 2 * (rays height h : ℝ) ≤ 2 / (N + 1) := by
    simp only [l, rays_eq, holes_eq _ _ le_rfl]
    rw [Finset.sum_filter, sum_levels dark N fun k => if dark k < bright N (N - k) then ((N + 1) * 2 ^ N ^ 2 : ℝ)⁻¹ * (dark k : ℕ) else 0, Fin.sum_univ_eq_sum_range fun k => (dark k : ℝ) * if dark k < bright N (N - k) then ((N + 1) * 2 ^ N ^ 2 : ℝ)⁻¹ * (dark k : ℕ) else 0]
    calc _ = ∑ x ∈ (Finset.range (N + 1)).filter (fun x => 2 * x ^ 2 < N ^ 2), (N + 1 : ℝ)⁻¹ * (1 / 2) ^ (N ^ 2 - 2 * x ^ 2) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx' : x ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          rw [bright, dark, show N - (N - x) = x by omega]
          have iff : 2 ^ x ^ 2 < 2 ^ (N ^ 2 - x ^ 2) ↔ 2 * x ^ 2 < N ^ 2 := by rw [Nat.pow_lt_pow_iff_right one_lt_two]; omega
          simp only [iff]
          split_ifs with g
          · push_cast
            rw [mul_inv, ← pw g.le, two_mul, pow_add]
            ring
          · rw [mul_zero]
      _ ≤ (N + 1 : ℝ)⁻¹ * 2 := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (halves _ fun x hx y hy h => ?_) (by positivity)
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
          simp only at h
          have : x ^ 2 = y ^ 2 := by omega
          exact Nat.pow_left_injective two_ne_zero this
      _ = _ := by rw [mul_comm, div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (add_le_add first last) hδ.le).trans_eq ?_
  field_simp
  norm_num

/-- **An evaporation with `N` quanta.** The hole starts with the energy `N` and loses one unit with every quantum. All assumptions of `Outflow.records` hold with `8πG = 1`, and the unchanging state with `N + 1` stages exists. -/
theorem evaporates (N : ℕ) : ((N : ℝ) ^ 2 / 2 ≤ N * N ∧ (N : ℝ) * (1 / 2) ≤ N ^ 2 / 2) ∧
    Blank.Written (∑ k, Outflow.stage (EuclideanSpace.basisFun (Fin (N + 1) × (Fin (N + 1) → Bool)) ℂ) (fun _ => 1) k) (Outflow.stage (EuclideanSpace.basisFun _ ℂ) fun _ => 1) (Outflow.outside (EuclideanSpace.basisFun _ ℂ)) := by
  refine ⟨?_, (Outflow.row _ (fun i => (N : ℝ) - i) _ fun _ => one_pos).1⟩
  have pi := Real.pi_pos.ne'
  have h := Outflow.records (G := 1 / (8 * Real.pi)) (E := fun i => (N : ℝ) - i) (N := N) (α := N) (β := 1) (by positivity) (fun i hi => sub_nonneg.mpr (Nat.cast_le.mpr hi)) (fun i _ => by push_cast; linarith)
    (fun i _ => by
      push_cast
      rw [show ((N : ℝ) - i - (N - (i + 1))) * (8 * Real.pi * (1 / (8 * Real.pi)) * (N - i)) = N - i by field_simp; ring]
      linarith [Nat.cast_nonneg (α := ℝ) i])
    fun i hi => by
      push_cast
      rw [show ((N : ℝ) - i - (N - (i + 1))) * (8 * Real.pi * (1 / (8 * Real.pi)) * (N - i)) = N - i by field_simp; ring]
      have : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      linarith
  simp only [Nat.cast_zero, sub_zero, sub_self] at h
  have x : 4 * Real.pi * (1 / (8 * Real.pi)) * (N : ℝ) ^ 2 - 4 * Real.pi * (1 / (8 * Real.pi)) * 0 ^ 2 = N ^ 2 / 2 := by field_simp; ring
  rwa [x] at h

#print axioms sum_levels
#print axioms holes_eq
#print axioms rays_eq
#print axioms split
#print axioms all
#print axioms dial
#print axioms black
#print axioms around
#print axioms halves
#print axioms evaporation
#print axioms evaporates
end Worked
