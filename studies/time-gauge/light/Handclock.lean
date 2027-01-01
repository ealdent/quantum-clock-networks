import Markrounds

/- **What the two hands of the clock show in a state that never changes.** `Counts` collects it. The slow wave and the fast wave are asked together, with exclusive answers. The answer says in which cell the numbers of quanta lie, and which marks the two waves show. Then the marks are the time of the matter, for a whole round of the slow wave, which is `q` rounds of the fast wave. And the same mark of the fast wave in different rounds belongs to different states of the matter, so the clock tells the rounds apart. `counts` proves this for every solution of the equation without time, if the errors are small enough. -/
namespace Handclock
open ContinuousLinearMap Cells Cellrest Goodcuts Cellcourse
open OneTime (turn turn_norm)
open Waveclocks (energy)
open Bodycourse Drifting Onedipole Norepeat Newround Twohands Markrounds

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **A clock that counts rounds.** There are `2 q i` marks for each wave. The cells begin at the numbers of the list `S`. A single quantum of the wave `k` has the strength `g k`.
* `wide`: the cells have no number in common, so all answers "cell `c`, marks `b`" exclude each other (`Cells.exclusive`, `Cells.strangers`).
* `others`: the chance for another answer is at most `δ`.
* `one`: for each cell `c` and each mark `a` there is one solution `ψ c a` of Schrödinger's equation in the two classical waves that belong to `c` and `a`. The matter that is left at the marks `j` of the slow wave and `a + j q` of the fast wave is `ψ c a` at the time `j π / (q i f₀)`, up to the turning of its phase. `j` goes through one round of the slow wave. The squares of the errors, each with the chance of its answer, add up to at most `δ`.
* `even`: along each history all marks have the same chance, up to `δ` in the sum.
* `rounds`: compare the marks `j` and `j + 2 i r` of the slow wave, with the same mark of the fast wave. There the fast wave has made `r` rounds in between. The states of the matter differ by more than a fixed amount, added up with the chances of the answers. -/
structure Counts (h d : W →L[ℂ] W) (f₀ E : ℝ) (q i : ℕ) (g : Bool → ℝ) (S : Finset ℕ) (Φ : (Bool →₀ ℕ) → W) (δ y : ℝ) : Prop where
  wide : Wide (q * i) S
  others : 1 - δ ≤ ∑ c ∈ cells Bool S, ∑ b ∈ dials Bool (q * i), ‖left (q * i) Φ c b‖ ^ 2
  one : ∃ ψ : (Bool → ℕ) → ℕ → ℝ → W, (∀ c a, Runs h d (two f₀ q (waves g (q * i) c a)) (ψ c a)) ∧
    ∑ c ∈ cells Bool S, ∑ a ∈ Finset.range (2 * (q * i)), ∑ j ∈ Finset.range (2 * (q * i)), ‖turn (-E * (j * (Real.pi / ((q * i : ℕ) * f₀)))) • left (q * i) Φ c (pair j (a + j * q)) - ψ c a (j * (Real.pi / ((q * i : ℕ) * f₀)))‖ ^ 2 ≤ δ
  even : ∑ c ∈ cells Bool S, ∑ a ∈ Finset.range (2 * (q * i)), ∑ j ∈ Finset.range (2 * (q * i)), |‖left (q * i) Φ c (pair j (a + j * q))‖ ^ 2 - ‖left (q * i) Φ c (pair 0 a)‖ ^ 2| ≤ δ
  rounds : ∀ r, 0 < r → r < q → y ≤ ∑ c ∈ cells Bool S, ∑ a ∈ Finset.range (2 * (q * i)), ∑ j ∈ Finset.range (2 * i * (q - r)), ‖own (left (q * i) Φ c (pair (j + 2 * i * r) (a + j * q))) - own (left (q * i) Φ c (pair j (a + j * q)))‖

omit [CompleteSpace W] in
/-- The same mark of the fast wave, `r` rounds later. -/
theorem later_round {q i : ℕ} (J0 : q * i ≠ 0) (Φ : (Bool →₀ ℕ) → W) (c : Bool → ℕ) (a j r : ℕ) : left (q * i) Φ c (pair (j + 2 * i * r) (a + (j + 2 * i * r) * q)) = left (q * i) Φ c (pair (j + 2 * i * r) (a + j * q)) :=
  left_back J0 Φ c fun k => by
    cases k
    · rfl
    · show (a + (j + 2 * i * r) * q) % (2 * (q * i)) = (a + j * q) % (2 * (q * i))
      rw [show a + (j + 2 * i * r) * q = a + j * q + 2 * (q * i) * r by ring, Nat.add_mul_mod_self_left]

/-- **Every solution without time counts the rounds**, if the cells are good. `X` bounds the rests on the cells, and `η` the errors. On the cells of the list `C` the two waves have allowed strengths, and the chance for these cells is at least one fourth. -/
theorem counts {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) {f₀ a₀ G y₀ E X η δ : ℝ} (f0 : 0 < f₀) {q i : ℕ} (q0 : 0 < q) (i0 : 0 < i) (y0 : 0 < y₀)
    (away : ∀ r, 0 < r → r < q → ∀ p ∈ Allowed a₀ G, ∀ ψ : ℝ → W, Runs h d (two f₀ q p) ψ → (∀ t, ‖ψ t‖ = ‖ψ 0‖) → y₀ * ‖ψ 0‖ ^ 2 ≤ differs f₀ q r ψ)
    {g : Bool → ℝ} {Φ : (Bool →₀ ℕ) → W} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (plain : ∀ n, ((E - energy (fun k => Twohands.rate q k * f₀) n : ℝ) : ℂ) • Φ n - h (Φ n) = Asklight.acts (fun k => (g k : ℂ) • d) Φ n)
    {S : Finset ℕ} (wide : Wide (q * i) S) (cover : 1 - δ ≤ ∑ c ∈ cells Bool S, ∑ n ∈ box (q * i) c, ‖Φ n‖ ^ 2)
    (small : ∀ z : Bool → ℂ, (∀ k, ‖z k‖ = 1) → ∑ c ∈ cells Bool S, ∑ m ∈ box (q * i) c, ‖∑ k, (more (q * i) c (fun k => (g k : ℂ) • d) Φ z k m + less (q * i) c (fun k => (g k : ℂ) • d) Φ z k m)‖ ^ 2 ≤ X)
    (η0 : 0 ≤ η) (hX : (2 * Real.pi / f₀) ^ 2 * X ≤ η ^ 2) (η1 : 3 * η ≤ 1 / 8) (ηδ : 3 * η ≤ δ) (ηy : 6 * η ≤ y₀ / (32 * (2 * Real.pi / f₀)))
    (fine : 4 * (‖h‖ + 2 * G * ‖d‖) * (Real.pi / ((q * i : ℕ) * f₀)) ≤ y₀ / (2 * (2 * Real.pi / f₀)))
    {C : Finset (Bool → ℕ)} (sub : C ⊆ cells Bool S) (good : ∀ c ∈ C, ∀ a < 2 * (q * i), waves g (q * i) c a ∈ Allowed a₀ G) (often : 1 / 4 ≤ ∑ c ∈ C, ∑ n ∈ box (q * i) c, ‖Φ n‖ ^ 2) :
    Counts h d f₀ E q i g S Φ δ (y₀ / (32 * (2 * Real.pi / f₀))) := by
  have J0 : q * i ≠ 0 := by positivity
  set J := q * i with hJ
  set τ := Real.pi / ((J : ℕ) * f₀) with hτ
  set P := 2 * Real.pi / f₀ with hP
  have P0 : 0 < P := by positivity
  obtain ⟨ψ, hψ, near⟩ := hands f0 self sym plain J0 (cells Bool S) small
  rw [← hτ] at near
  have near := near.trans hX
  have η2 : η ^ 2 ≤ η := by nlinarith
  -- all answers in one list
  set I := cells Bool S ×ˢ (Finset.range (2 * J) ×ˢ Finset.range (2 * J)) with hI
  set x : (Bool → ℕ) × ℕ × ℕ → W := fun p => turn (-E * (p.2.2 * τ)) • left J Φ p.1 (pair p.2.2 (p.2.1 + p.2.2 * q)) with hx
  set z : (Bool → ℕ) × ℕ × ℕ → W := fun p => ψ p.1 p.2.1 (p.2.2 * τ) with hz
  have flat : ∀ F : (Bool → ℕ) × ℕ × ℕ → ℝ, ∑ p ∈ I, F p = ∑ c ∈ cells Bool S, ∑ a ∈ Finset.range (2 * J), ∑ j ∈ Finset.range (2 * J), F (c, a, j) := fun F => by
    rw [hI, Finset.sum_product]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_product _ _ _
  have nx : ∀ p, ‖x p‖ = ‖left J Φ p.1 (pair p.2.2 (p.2.1 + p.2.2 * q))‖ := fun p => by rw [hx]; simp only; rw [norm_smul, turn_norm, one_mul]
  have cellsum : ∑ c ∈ cells Bool S, ∑ n ∈ box J c, ‖Φ n‖ ^ 2 ≤ 1 := by
    rw [← Finset.sum_biUnion fun c hc c' hc' ne => cells_apart wide hc hc' ne]
    exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) one
  have xone : ∑ p ∈ I, ‖x p‖ ^ 2 ≤ 1 := by
    rw [flat]
    simp only [nx]
    rw [Finset.sum_congr rfl fun c _ => by_history J0 q Φ c]
    exact cellsum
  have xz : ∑ p ∈ I, ‖x p - z p‖ ^ 2 ≤ η ^ 2 := by rw [flat]; exact near
  have all := (lists_near I x z η0 xone xz).trans (by linarith : 2 * η + η ^ 2 ≤ 3 * η)
  have zlen : ∀ c a (j : ℕ), ‖z (c, a, j)‖ = ‖left J Φ c (pair 0 a)‖ := fun c a j => by rw [hz]; simp only; rw [(hψ c a).2.1, (hψ c a).1]
  have sqs : ∀ p, |‖x p‖ ^ 2 - ‖z p‖ ^ 2| ≤ (‖x p‖ + ‖z p‖) * ‖x p - z p‖ := fun p => by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x p‖ + ‖z p‖)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
  have ev : ∑ p ∈ I, |‖x p‖ ^ 2 - ‖z p‖ ^ 2| ≤ 3 * η := (Finset.sum_le_sum fun p _ => sqs p).trans all
  refine ⟨wide, ?_, ⟨ψ, fun c a => (hψ c a).2.2, near.trans (by linarith)⟩, ?_, fun r r0 rq => ?_⟩
  · rw [Finset.sum_congr rfl fun c _ => whole J0 Φ c]
    exact cover
  · rw [flat] at ev
    simp only [nx, zlen] at ev
    exact ev.trans ηδ
  · -- the states of the matter, and the solutions
    set u : (Bool → ℕ) → ℕ → ℕ → ℝ := fun c a j => ‖own (x (c, a, j)) - own (z (c, a, j))‖ with hu
    have usum : ∑ c ∈ cells Bool S, ∑ a ∈ Finset.range (2 * J), ∑ j ∈ Finset.range (2 * J), u c a j ≤ 3 * η := by
      have k := (Finset.sum_le_sum fun p (_ : p ∈ I) => Lawmoves.own_near (x p) (z p)).trans all
      rwa [flat] at k
    have ox : ∀ c a j, own (x (c, a, j)) = own (left J Φ c (pair j (a + j * q))) := fun c a j => own_turn (turn_norm _) _
    set N := 2 * i * (q - r) with hN
    have NJ : N + 2 * i * r = 2 * J := by
      rw [hN, hJ, ← mul_add, Nat.sub_add_cancel rq.le]
      ring
    have u0 : ∀ c a j, 0 ≤ u c a j := fun _ _ _ => norm_nonneg _
    have shift : ∀ c a, ∑ j ∈ Finset.range N, (u c a (j + 2 * i * r) + u c a j) ≤ 2 * ∑ j ∈ Finset.range (2 * J), u c a j := fun c a => by
      rw [Finset.sum_add_distrib, (two_mul : ∀ x : ℝ, 2 * x = x + x)]
      refine add_le_add ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show N ≤ 2 * J by omega)) fun j _ _ => u0 c a j)
      have e : ∑ j ∈ Finset.range N, u c a (j + 2 * i * r) = ∑ j ∈ (Finset.range N).image (· + 2 * i * r), u c a j := (Finset.sum_image fun _ _ _ _ h => Nat.add_right_cancel h).symm
      rw [e]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => u0 c a j
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
      have := Finset.mem_range.mp hj'
      exact Finset.mem_range.mpr (by omega)
    set D : (Bool → ℕ) → ℕ → ℝ := fun c a => ∑ j ∈ Finset.range N, ‖own (left J Φ c (pair (j + 2 * i * r) (a + j * q))) - own (left J Φ c (pair j (a + j * q)))‖ with hD
    have D0 : ∀ c a, 0 ≤ D c a := fun c a => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have Dlow : ∀ c a, ∑ j ∈ Finset.range N, ‖own (z (c, a, j + 2 * i * r)) - own (z (c, a, j))‖ ≤ D c a + 2 * ∑ j ∈ Finset.range (2 * J), u c a j := fun c a => by
      refine le_trans ?_ (add_le_add le_rfl (shift c a))
      rw [hD, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← later_round J0, ← ox, ← ox]
      have e : own (z (c, a, j + 2 * i * r)) - own (z (c, a, j)) = (own (x (c, a, j + 2 * i * r)) - own (x (c, a, j))) - (own (x (c, a, j + 2 * i * r)) - own (z (c, a, j + 2 * i * r))) + (own (x (c, a, j)) - own (z (c, a, j))) := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le (own (x (c, a, j + 2 * i * r)) - own (x (c, a, j))) (own (x (c, a, j + 2 * i * r)) - own (z (c, a, j + 2 * i * r)))
      simp only [hu]
      linarith
    have each : ∀ c ∈ C, ∀ a ∈ Finset.range (2 * J), y₀ / (2 * P) * ∑ j ∈ Finset.range (2 * J), ‖z (c, a, j)‖ ^ 2 ≤ ∑ j ∈ Finset.range N, ‖own (z (c, a, j + 2 * i * r)) - own (z (c, a, j))‖ := fun c hc a ha => by
      have hp := good c hc a (Finset.mem_range.mp ha)
      have run := (hψ c a).2.2
      have len := (hψ c a).2.1
      have k := marks_differ self sym f0 rq i0 hp run len (away r r0 rq _ hp _ run len)
      rw [← hJ, ← hτ, ← hP] at k
      have e : ∑ j ∈ Finset.range (2 * J), ‖z (c, a, j)‖ ^ 2 = 2 * (J : ℕ) * ‖ψ c a 0‖ ^ 2 := by
        simp only [hz, len]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      rw [e]
      refine le_trans ?_ k
      have half : y₀ / (2 * P) ≤ y₀ / P - 4 * (‖h‖ + 2 * G * ‖d‖) * τ := by
        have : y₀ / P = y₀ / (2 * P) + y₀ / (2 * P) := by field_simp; norm_num
        linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left half (by positivity)
    have zmuch : 1 / 8 ≤ ∑ c ∈ C, ∑ a ∈ Finset.range (2 * J), ∑ j ∈ Finset.range (2 * J), ‖z (c, a, j)‖ ^ 2 := by
      have a1 : ∑ c ∈ C, ∑ a ∈ Finset.range (2 * J), ∑ j ∈ Finset.range (2 * J), ‖x (c, a, j)‖ ^ 2 = ∑ c ∈ C, ∑ n ∈ box J c, ‖Φ n‖ ^ 2 := by
        simp only [nx]
        exact Finset.sum_congr rfl fun c _ => by_history J0 q Φ c
      have a2 : ∑ c ∈ C, ∑ a ∈ Finset.range (2 * J), ∑ j ∈ Finset.range (2 * J), |‖x (c, a, j)‖ ^ 2 - ‖z (c, a, j)‖ ^ 2| ≤ 3 * η := by
        rw [flat] at ev
        exact (Finset.sum_le_sum_of_subset_of_nonneg sub fun c _ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => abs_nonneg _).trans ev
      have a3 : ∑ c ∈ C, ∑ a ∈ Finset.range (2 * J), ∑ j ∈ Finset.range (2 * J), ‖x (c, a, j)‖ ^ 2 ≤ ∑ c ∈ C, ∑ a ∈ Finset.range (2 * J), ∑ j ∈ Finset.range (2 * J), (‖z (c, a, j)‖ ^ 2 + |‖x (c, a, j)‖ ^ 2 - ‖z (c, a, j)‖ ^ 2|) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => by linarith [le_abs_self (‖x (c, a, j)‖ ^ 2 - ‖z (c, a, j)‖ ^ 2)]
      simp only [Finset.sum_add_distrib] at a3
      linarith
    have b1 : y₀ / (2 * P) * (1 / 8) ≤ ∑ c ∈ C, ∑ a ∈ Finset.range (2 * J), (D c a + 2 * ∑ j ∈ Finset.range (2 * J), u c a j) := by
      refine (mul_le_mul_of_nonneg_left zmuch (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a ha => (each c hc a ha).trans (Dlow c a)
    have b2 : ∑ c ∈ C, ∑ a ∈ Finset.range (2 * J), (D c a + 2 * ∑ j ∈ Finset.range (2 * J), u c a j) ≤ ∑ c ∈ cells Bool S, ∑ a ∈ Finset.range (2 * J), (D c a + 2 * ∑ j ∈ Finset.range (2 * J), u c a j) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun c _ _ => Finset.sum_nonneg fun a _ => add_nonneg (D0 c a) (mul_nonneg two_pos.le (Finset.sum_nonneg fun j _ => u0 c a j))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at b2
    have b3 : y₀ / (2 * P) * (1 / 8) = y₀ / (32 * P) + y₀ / (32 * P) := by field_simp; norm_num
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at b1
    show y₀ / (32 * P) ≤ ∑ c ∈ cells Bool S, ∑ a ∈ Finset.range (2 * J), D c a
    linarith

#print axioms later_round
#print axioms counts
end Handclock
