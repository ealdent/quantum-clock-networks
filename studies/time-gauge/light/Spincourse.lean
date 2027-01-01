import Spinnumber
import Onehistory

/- **Schrödinger's equation with the angle of a turning body in place of the time.** `φ` is a state of matter and a turning body with one exact energy. `ahead φ` is the part in which the body turns forward. `Wavedial.view` is the state of the matter at the angle `θ` of the body. Near the angular momentum `N` the energies of turning go up nearly evenly: the next one is higher by `f`, and the steps change only slowly (`bend`). **Then the matter obeys Schrödinger's equation with a force that turns with the frequency `f`, and with a rest `slack` that is at most a constant times `κ + 1 / J ^ 2`, at every angle** (`angle_moves`, `slack_small`). For a rigid body `κ` is `f / (2 N)`. -/
namespace Spincourse
open ContinuousLinearMap Nearnumber Wavedial Wavecourse Mustturn Spinnumber
open OneTime (turn turn_norm turn_add)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The part of the state in which the body turns forward. -/
def ahead (φ : ℤ → W) (n : ℕ) : W := φ n

/-- How far the energy of turning is from even steps `f` around `N`. -/
noncomputable def bend (e : ℤ → ℝ) (f c : ℝ) (N : ℕ) (n : ℕ) : ℝ := e n - c - f * ((n : ℝ) - N)

/-- One term at an end of the block. -/
noncomputable def edge (d : W →L[ℂ] W) (φ : ℤ → W) (x : ℝ) (m : ℤ) : W := turn x • d (φ m)

/-- **The rest**: the uneven steps of the energy, and what happens at the two ends of the block. -/
noncomputable def slack (e : ℤ → ℝ) (d : W →L[ℂ] W) (f c : ℝ) (N J : ℕ) (φ : ℤ → W) (θ : ℝ) : W :=
  ∑ n ∈ block N J, turn (n * θ) • ((bend e f c N n : ℝ) : ℂ) • φ n
  + (edge d φ ((N - J : ℕ) * θ) ((N - J : ℕ) - 1) - edge d φ ((N + J : ℕ) * θ) ((N + J : ℕ) - 1))
  + (edge d φ ((N + J : ℕ) * θ - θ) (N + J : ℕ) - edge d φ ((N - J : ℕ) * θ - θ) (N - J : ℕ))

theorem block_nat (N J : ℕ) : block N J = Finset.Ico (N - J) (N + J) := by rw [block, Nat.floor_natCast]

/-- The energies of the matter and of the interaction, seen at the angle `θ`. -/
theorem acted_view (h d : W →L[ℂ] W) (e : ℤ → ℝ) (f c : ℝ) (N J : ℕ) (φ : ℤ → W) (θ : ℝ) :
    ∑ n ∈ block N J, turn (n * θ) • acted h d φ n = h (view N J (ahead φ) θ) + ((2 * Real.cos θ : ℝ) : ℂ) • d (view N J (ahead φ) θ) + (slack e d f c N J φ θ - ∑ n ∈ block N J, turn (n * θ) • ((bend e f c N n : ℝ) : ℂ) • φ n) := by
  have le : N - J ≤ N + J := by omega
  have s1 := slide (fun n : ℕ => edge d φ (n * θ) ((n : ℤ) - 1)) le
  have s2 := slide (fun n : ℕ => edge d φ (n * θ - θ) n) le
  have e1 : ∀ n : ℕ, edge d φ ((n + 1 : ℕ) * θ) (((n + 1 : ℕ) : ℤ) - 1) = turn θ • turn (n * θ) • d (φ n) := fun n => by
    rw [edge, smul_smul, ← turn_add]
    push_cast
    rw [add_sub_cancel_right]
    congr 2
    ring
  have e2 : ∀ n : ℕ, edge d φ ((n + 1 : ℕ) * θ - θ) ((n + 1 : ℕ) : ℤ) = turn (n * θ) • d (φ (n + 1)) := fun n => by
    rw [edge]
    push_cast
    congr 2
    ring
  have e3 : ∀ n : ℕ, edge d φ (n * θ - θ) n = turn (-θ) • turn (n * θ) • d (φ n) := fun n => by
    rw [edge, smul_smul, ← turn_add]
    congr 2
  simp only [e1] at s1
  simp only [e2] at s2
  have two : ((2 * Real.cos θ : ℝ) : ℂ) = turn θ + turn (-θ) := by
    rw [turn, turn]
    push_cast
    rw [Complex.two_cos]
  have v0 : ∀ B : W →L[ℂ] W, B (view N J (ahead φ) θ) = ∑ n ∈ Finset.Ico (N - J) (N + J), turn (n * θ) • B (φ n) := fun B => by
    rw [view, map_sum, block_nat]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul, ahead]
  rw [two, v0, v0, block_nat, slack, block_nat, add_smul, Finset.smul_sum, Finset.smul_sum]
  have s2' : ∑ n ∈ Finset.Ico (N - J) (N + J), turn (n * θ) • d (φ (n + 1)) = ∑ n ∈ Finset.Ico (N - J) (N + J), turn (-θ) • turn (n * θ) • d (φ n) + (edge d φ ((N + J : ℕ) * θ - θ) (N + J : ℕ) - edge d φ ((N - J : ℕ) * θ - θ) (N - J : ℕ)) := by
    rw [← Finset.sum_congr rfl fun n _ => e3 n, s2]
    abel
  have split : ∑ n ∈ Finset.Ico (N - J) (N + J), turn (n * θ) • acted h d φ n = ∑ n ∈ Finset.Ico (N - J) (N + J), turn (n * θ) • h (φ n) + ∑ n ∈ Finset.Ico (N - J) (N + J), edge d φ (n * θ) ((n : ℤ) - 1) + ∑ n ∈ Finset.Ico (N - J) (N + J), turn (n * θ) • d (φ (n + 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by rw [acted, smul_add, smul_add, edge]
  rw [split, s1, s2']
  abel

/-- **Schrödinger's equation in the angle of the body.** This is exact. -/
theorem angle_moves {e : ℤ → ℝ} {f c E : ℝ} {h d : W →L[ℂ] W} {φ : ℤ → W} (N J : ℕ) (rule : ∀ n ∈ block N J, ((E - e n : ℝ) : ℂ) • φ n = acted h d φ n) (t : ℝ) :
    HasDerivAt (fun t => turn (-(E - c + f * N) * t) • view N J (ahead φ) (f * t)) (-Complex.I • (total h d f 1 t (turn (-(E - c + f * N) * t) • view N J (ahead φ) (f * t)) + turn (-(E - c + f * N) * t) • slack e d f c N J φ (f * t))) t := by
  set w := E - c + f * N with hw
  have tm : ∀ a t : ℝ, HasDerivAt (fun t => turn (a * t)) ((a * Complex.I : ℂ) * turn (a * t)) t := fun a t => by
    have k := ((((hasDerivAt_id t).const_mul a).ofReal_comp).mul_const Complex.I).cexp
    refine k.congr_deriv ?_
    simp only [turn, id, mul_one]
    ring
  have shape : ∀ t, turn (-w * t) • view N J (ahead φ) (f * t) = ∑ n ∈ block N J, turn ((f * n - w) * t) • φ n := fun t => by
    rw [view, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_smul, ← turn_add, ahead]
    congr 2
    ring
  have k : HasDerivAt (fun t => ∑ n ∈ block N J, turn ((f * n - w) * t) • φ n) (∑ n ∈ block N J, (((f * n - w : ℝ) * Complex.I : ℂ) * turn ((f * n - w) * t)) • φ n) t := HasDerivAt.fun_sum fun n _ => (tm (f * n - w) t).smul_const (φ n)
  rw [← funext shape] at k
  refine k.congr_deriv ?_
  have whole : total h d f 1 t (turn (-w * t) • view N J (ahead φ) (f * t)) + turn (-w * t) • slack e d f c N J φ (f * t) = turn (-w * t) • (∑ n ∈ block N J, turn (n * (f * t)) • acted h d φ n + ∑ n ∈ block N J, turn (n * (f * t)) • ((bend e f c N n : ℝ) : ℂ) • φ n) := by
    rw [acted_view h d e f c, map_smul, total, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, mul_one, ← smul_add]
    congr 1
    abel
  rw [whole, ← Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have x : turn (-w * t) * turn (n * (f * t)) = turn ((f * n - w) * t) := by rw [← turn_add]; congr 1; ring
  have y : ((E - e n : ℝ) : ℂ) + ((bend e f c N n : ℝ) : ℂ) = ((w - f * n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, hw, bend]
    congr 1
    ring
  rw [← rule n hn, ← smul_add, ← add_smul, y, smul_smul (turn (-w * t)), x]
  push_cast
  module

/-- What is known about the angular momentum, in the form that is used here. -/
def Sharp (N : ℕ) (C : ℝ) (φ : ℤ → W) : Prop := ∀ n, ‖φ n‖ * off N n ^ 4 ≤ C

omit [InnerProductSpace ℂ W] in
theorem Sharp.at_most {N : ℕ} {C : ℝ} {φ : ℤ → W} (s : Sharp N C φ) (n : ℤ) : off N n ^ 2 * ‖φ n‖ ≤ C * (off N n ^ 2)⁻¹ ∧ ‖φ n‖ ≤ C * (off N n ^ 2)⁻¹ := by
  have a := off_one N n
  have p : off N n ^ 2 * ‖φ n‖ ≤ C * (off N n ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) (s n)
  exact ⟨p, (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ a)).trans p⟩

omit [InnerProductSpace ℂ W] in
theorem Sharp.near {N : ℕ} {C : ℝ} {φ : ℤ → W} (s : Sharp N C φ) : Near (N : ℝ) C (ahead φ) := fun n => by
  have a := off_one N n
  have e : √(away N n) ^ 6 = off N n ^ 3 := by rw [off_nat, show 6 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (zero_le_one.trans (away_one N n))]
  rw [e, ahead]
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (s n)
  exact pow_le_pow_right₀ a (by norm_num)

theorem edge_small {N J : ℕ} {C G : ℝ} {φ : ℤ → W} {d : W →L[ℂ] W} (s : Sharp N C φ) (C0 : 0 ≤ C) (hG : ‖d‖ ≤ G) (J0 : 0 < J) (x : ℝ) {m : ℤ} (hm : (J : ℝ) / 2 ≤ off N m) : ‖edge d φ x m‖ ≤ 4 * G * C * (1 / (J : ℝ) ^ 2) := by
  have j : (0 : ℝ) < J := by exact_mod_cast J0
  have G0 : 0 ≤ G := (norm_nonneg d).trans hG
  have a : (off N m ^ 2)⁻¹ ≤ 4 * (1 / (J : ℝ) ^ 2) := by
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hm 2)).trans (le_of_eq ?_)
    field_simp
    norm_num
  rw [edge, norm_smul, turn_norm, one_mul]
  refine (d.le_opNorm _).trans ((mul_le_mul hG ((s.at_most m).2.trans (mul_le_mul_of_nonneg_left a C0)) (norm_nonneg _) G0).trans (le_of_eq (by ring)))

/-- The ends of the block are far from `N` and from `- N`. -/
theorem ends {N J : ℕ} (le : J < N) : (J : ℝ) / 2 ≤ off N ((N - J : ℕ) - 1) ∧ (J : ℝ) / 2 ≤ off N ((N + J : ℕ) - 1) ∧ (J : ℝ) / 2 ≤ off N (N + J : ℕ) ∧ (J : ℝ) / 2 ≤ off N (N - J : ℕ) := by
  have j : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have l : (J : ℝ) + 1 ≤ N := by exact_mod_cast le
  unfold off
  push_cast [Nat.cast_sub le.le]
  have a1 : |(N : ℝ) - J - 1| = N - J - 1 := abs_of_nonneg (by linarith)
  have a2 : |(N : ℝ) + J - 1| = N + J - 1 := abs_of_nonneg (by linarith)
  have a3 : |(N : ℝ) + J| = N + J := abs_of_nonneg (by linarith)
  have a4 : |(N : ℝ) - J| = N - J := abs_of_nonneg (by linarith)
  rw [a1, a2, a3, a4]
  have b1 := neg_abs_le ((N : ℝ) - J - 1 - N)
  have b2 := le_abs_self ((N : ℝ) + J - 1 - N)
  have b3 := le_abs_self ((N : ℝ) + J - N)
  have b4 := neg_abs_le ((N : ℝ) - J - N)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The rest is small at every angle.** -/
theorem slack_small {e : ℤ → ℝ} {d : W →L[ℂ] W} {f c κ C G S : ℝ} {N J : ℕ} {φ : ℤ → W} (s : Sharp N C φ) (C0 : 0 ≤ C) (κ0 : 0 ≤ κ) (hG : ‖d‖ ≤ G) (even : ∀ n : ℕ, |bend e f c N n| ≤ κ * ((n : ℝ) - N) ^ 2) (J0 : 0 < J) (le : J < N) (S0 : 0 ≤ S) (hS : ∑ n ∈ block N J, (away N n ^ 2)⁻¹ ≤ S) (θ : ℝ) : ‖slack e d f c N J φ θ‖ ≤ C * (S + 16 * G) * (κ + 1 / (J : ℝ) ^ 2) := by
  have j : (0 : ℝ) < J := by exact_mod_cast J0
  have G0 : 0 ≤ G := (norm_nonneg d).trans hG
  obtain ⟨f1, f2, f3, f4⟩ := ends le
  have e1 := edge_small s C0 hG J0 ((N - J : ℕ) * θ) f1
  have e2 := edge_small s C0 hG J0 ((N + J : ℕ) * θ) f2
  have e3 := edge_small s C0 hG J0 ((N + J : ℕ) * θ - θ) f3
  have e4 := edge_small s C0 hG J0 ((N - J : ℕ) * θ - θ) f4
  have m : ‖∑ n ∈ block N J, turn (n * θ) • ((bend e f c N n : ℝ) : ℂ) • φ n‖ ≤ κ * (C * S) := by
    refine (norm_sum_le_of_le _ (n := fun n => κ * (C * (away N n ^ 2)⁻¹)) fun n _ => ?_).trans ?_
    · rw [norm_smul, norm_smul, turn_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have a := mul_le_mul_of_nonneg_right (even n) (norm_nonneg (φ n))
      have b : ((n : ℝ) - N) ^ 2 ≤ off N n ^ 2 := by
        rw [off_nat, ← sq_abs, away]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have c := (s.at_most n).1
      rw [off_nat] at b c
      refine a.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans c) κ0
    · rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS C0) κ0
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add m ((norm_sub_le _ _).trans (add_le_add e1 e2)))) ((norm_sub_le _ _).trans (add_le_add e3 e4))).trans ?_)
  have u : 0 ≤ 1 / (J : ℝ) ^ 2 := by positivity
  nlinarith [mul_nonneg (mul_nonneg C0 S0) u, mul_nonneg (mul_nonneg C0 G0) κ0]

#print axioms block_nat
#print axioms acted_view
#print axioms angle_moves
#print axioms Sharp.at_most
#print axioms Sharp.near
#print axioms edge_small
#print axioms ends
#print axioms slack_small
end Spincourse
