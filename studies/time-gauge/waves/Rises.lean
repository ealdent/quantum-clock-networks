import Second
import Actual

/- For every kind of homogeneous space the energy of the waves, on their own
   scale, grows more slowly than any power of the size. -/
namespace Rises
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth Level Stands Slopes Undress Weigh Spread Second
open scoped ContDiff

variable {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C a b : ℝ} {e : Fin N → Shape n} {f v ρ : ℝ → Shape n → V}

/-- A bound at each amplitude by a state, its slopes and another state. -/
theorem cover_sum {F G H : States n V} {D : Fin n → States n V} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ x, ‖F x‖ ≤ c * (‖G x‖ + ∑ j, ‖D j x‖ + ‖H x‖)) : ‖F‖ ≤ c * (‖G‖ + ∑ j, ‖D j‖ + ‖H‖) := by
  have := cover (Finset.univ : Finset (Option (Option (Fin n)))) (F := F) (G := fun i => match i with | none => G | some none => H | some (some j) => D j) (c := fun _ => c) (fun _ _ => c0) (by
    intro x; rw [Fintype.sum_option, Fintype.sum_option]; simp only; rw [← Finset.mul_sum]; linarith [h x])
  rw [Fintype.sum_option, Fintype.sum_option] at this
  simp only at this
  rw [← Finset.mul_sum] at this
  linarith

/-- The slopes together. -/
theorem slopes_le {f : Shape n → V} (o : Ok f) : ∑ j, ‖pack (dir (axis j) f)‖ ≤ n * (‖pack f‖ + ‖pack (kin f)‖) := by
  have one : ∀ j, ‖pack (dir (axis j) f)‖ ≤ ‖pack f‖ + ‖pack (kin f)‖ := fun j => by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ((Actual.slope_le o j).trans ?_)
    nlinarith [norm_nonneg (pack f), norm_nonneg (pack (kin f))]
  calc _ ≤ ∑ _j : Fin n, (‖pack f‖ + ‖pack (kin f)‖) := Finset.sum_le_sum fun j _ => one j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- What else acts stays small for the energy too. -/
theorem level_mild (T : Firm w C) {A m : ℝ} (Q : Mild w f ρ A m) {s : ℝ} (s1 : 1 ≤ s) (t1 : thin w s ≤ 1) (of : Ok (f s)) (or : Ok (ρ s)) :
    w.pace s * ‖pack (level w C s (ρ s))‖ ≤ A * s ^ (-m) * (‖pack (high w C (f s))‖ + (n + 1) * (thin w s * ‖pack (kin (f s))‖ + ‖pack (f s)‖)) := by
  have s0 : 0 < s := by linarith
  have pc := pace_pos (w := w) s0
  have th := thin0 (w := w) s0
  have A0 := Q.A0
  have P : 0 < s ^ (-m) := Real.rpow_pos_of_pos s0 _
  have h1 : w.pace s * ‖pack (high w C (ρ s))‖ ≤ A * s ^ (-m) * ‖pack (high w C (f s))‖ := by
    have := cover_one (F := pack (high w C (ρ s))) (G := pack (high w C (f s))) (c := A * s ^ (-m) / w.pace s) (by positivity) fun x => by
      have u : 0 ≤ w.U x + C := by linarith [T.one x]
      rw [(or.high T).at_, (of.high T).at_, high, high, norm_smul, norm_smul, norm_real, Real.norm_of_nonneg u, div_mul_eq_mul_div, le_div_iff₀ pc]
      have := mul_le_mul_of_nonneg_left (Q.here s s1 x) u
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ pc] at this
    linarith
  have h2 : w.pace s * ‖pack (kin (ρ s))‖ ≤ A * s ^ (-m) * (‖pack (kin (f s))‖ + ∑ j, ‖pack (dir (axis j) (f s))‖ + ‖pack (f s)‖) := by
    have := cover_sum (F := pack (kin (ρ s))) (G := pack (kin (f s))) (D := fun j => pack (dir (axis j) (f s))) (H := pack (f s)) (c := A * s ^ (-m) / w.pace s) (by positivity) fun x => by
      simp only [fun j => (of.dir (axis j)).at_]
      rw [or.kin.at_, of.kin.at_, of.at_, div_mul_eq_mul_div, le_div_iff₀ pc]
      linarith [Q.bend s s1 x]
    rw [div_mul_eq_mul_div, le_div_iff₀ pc] at this
    linarith
  have h3 := slopes_le of
  have h4 : ‖pack (level w C s (ρ s))‖ ≤ ‖pack (high w C (ρ s))‖ + thin w s * ‖pack (kin (ρ s))‖ := by
    rw [level_pack T or.1 or.2]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_real, Real.norm_of_nonneg th]
  have k0 := norm_nonneg (pack (kin (f s)))
  have f0 := norm_nonneg (pack (f s))
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 : thin w s * (‖pack (kin (f s))‖ + ∑ j, ‖pack (dir (axis j) (f s))‖ + ‖pack (f s)‖) ≤ (n + 1) * (thin w s * ‖pack (kin (f s))‖ + ‖pack (f s)‖) := by
    have a1 := mul_le_mul_of_nonneg_left h3 th
    have a2 := mul_le_mul_of_nonneg_right t1 (mul_nonneg (by linarith : 0 ≤ (n : ℝ) + 1) f0)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h4 pc.le
  have h7 := mul_le_mul_of_nonneg_left h2 th
  have h8 := mul_le_mul_of_nonneg_left h5 (mul_nonneg A0 P.le)
  linarith

/-- The weights stay below one number, on the scale of the waves. -/
theorem weights (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ᶠ s in atTop, 1 / 2 * b * thin w s * ∑ i, ‖pack (put (expo (e i)) (f s))‖ ^ 2 ≤ Γ ∧ 1 / 2 * b * thin w s * ∑ i, ‖pack (put (expo (e i)) (v s))‖ ^ 2 ≤ Γ := by
  choose K K0 hK using fun i => spreads F.smooth r hf Q (e i)
  have b0 := F.b0
  have c0 := w.c0
  refine ⟨1 / 2 * b * w.c * ∑ i, K i, mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => K0 i), ?_⟩
  filter_upwards [eventually_all.mpr hK, eventually_ge_atTop 1] with s h s1
  have s0 : 0 < s := by linarith
  have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
  have one : ∀ {X : Fin N → ℝ}, (∀ i, X i ≤ K i * s ^ (2 * (Real.sqrt w.c * ‖e i‖))) → 1 / 2 * b * thin w s * ∑ i, X i ≤ 1 / 2 * b * w.c * ∑ i, K i := fun {X} hX => by
    have h1 : s ^ (-(w.r + 2)) * ∑ i, X i ≤ ∑ i, K i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 := mul_le_mul_of_nonneg_left (hX i) (P (-(w.r + 2))).le
      have h3 : s ^ (-(w.r + 2)) * s ^ (2 * (Real.sqrt w.c * ‖e i‖)) ≤ 1 := by
        rw [← Real.rpow_add s0]; exact Real.rpow_le_one_of_one_le_of_nonpos s1 (by linarith [F.cone i])
      have h4 := mul_le_mul_of_nonneg_left h3 (K0 i)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / 2 * b * w.c)
    simp only [thin]
    linarith
  exact ⟨one fun i => (h i).1, one fun i => (h i).2⟩

#print axioms cover_sum
#print axioms level_mild
#print axioms weights
end Rises
