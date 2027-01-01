import Nearlevels

/- **A body with infinitely many levels in strong light has no state of its own**, in any state of the whole that never changes. This is `Commontime.no_body_state` for a body whose levels need not be finite in number and whose energy need not be bounded, such as an atom in a box. The body `Q` is any Hilbert space. Its levels `u n` are orthonormal and total, the level `n` has the energy `e n`, and the body alone turns each level at its energy (`Turns`). Take a finite set `F` of levels in which light of one frequency leaves no state alone (`Leastlevels.Wakes`). Then for every state `p` of the body, the part of the whole in which the body is not in `p` is at least `c` times the intensity of this light at the body, up to `δ` and up to the part of the whole in which the body is outside the levels `F` (`no_level_state`).

The proof does not ask the body for a state in each history, so it needs no division of the histories and no finite basis. If the body were nearly in `p` in the whole, it would be nearly in `p` in every history at all times (`Levelrates`), so the steps between finitely many levels would hardly change. They have rates although the energy is unbounded (`Manylevels.hop_rate`). So the light and the energy would do hardly anything to the steps in `p` (`steps`), and so to a state `p'` within `F` close to `p` (`weighed`). But they do at least as much as the light is strong (`Leastlevels.floor`). -/
namespace Nostate
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves)
open Waveclocks (Field law beside hand)
open Truecounts (dim)
open Truelight (glow)
open Howstrong (felt moving_strong)
open Bodylight (intensity felt_near felt_small)
open Ownmoves (hand_after dim_after)
open Nearlykept (sizes_near)
open Friedmann (step step_at)
open Standstill Restless Onlyeven Samepitch Pushed Anylight Bodylaw Eachbody Notalone Populated Manylevels Leastlevels Levelrates Nearlevels

section numbers

/-- An error that is small enough for three purposes. -/
theorem errors {ε₀ δ A : ℝ} (e0 : 0 < ε₀) (δ0 : 0 < δ) (A0 : 0 < A) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ δ ^ 2 / 18 ∧ A * ε ≤ δ / 3 := by
  refine ⟨min ε₀ (min (δ ^ 2 / 18) (δ / (3 * A))), lt_min e0 (lt_min (by positivity) (by positivity)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have h := (min_le_right ε₀ _).trans (min_le_right (δ ^ 2 / 18) (δ / (3 * A)))
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- The numbers of the proof, put together. -/
theorem count {c₁ G n L I S η o d ε δ : ℝ} (c0 : 0 < c₁) (G0 : 0 ≤ G) (L0 : 0 < L) (η0 : 0 ≤ η) (o0 : 0 ≤ o) (δ0 : 0 < δ)
    (h1 : c₁ * S ≤ n ^ 2 * (3 * (9 * L * √(η ^ 2 + 2 * ε) + δ / 3) + 4 * L * d)) (h2 : I ≤ G * S + (1 + 4 * G ^ 2) * ε) (h3 : d ≤ 3 * (o + η)) (e1 : ε ≤ δ ^ 2 / 18) (e2 : c₁ * (1 + 4 * G ^ 2) * ε ≤ δ / 3) :
    c₁ / (G * n ^ 2 * (57 * L + 2) + 1) * I - δ - o ≤ η := by
  have hr : √(η ^ 2 + 2 * ε) ≤ η + δ / 3 := by
    rw [show η + δ / 3 = √((η + δ / 3) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg η0 δ0.le])
  obtain ⟨r, er⟩ : ∃ r, r = √(η ^ 2 + 2 * ε) := ⟨_, rfl⟩
  rw [← er] at hr h1
  have Gn : 0 ≤ G * n ^ 2 := by positivity
  have K0 : 0 < G * n ^ 2 * (57 * L + 2) + 1 := by positivity
  have a : 27 * L * r + δ + 4 * L * d ≤ (57 * L + 2) * (η + o + δ) := by
    nlinarith [mul_le_mul_of_nonneg_left hr L0.le, mul_le_mul_of_nonneg_left h3 L0.le, mul_nonneg L0.le η0, mul_nonneg L0.le o0, mul_nonneg L0.le δ0.le]
  have b := mul_le_mul_of_nonneg_left a Gn
  have c := mul_le_mul_of_nonneg_left h2 c0.le
  have d' := mul_le_mul_of_nonneg_left h1 G0
  have all : c₁ * I ≤ (G * n ^ 2 * (57 * L + 2) + 1) * (η + o + δ) := by nlinarith
  have fin : c₁ / (G * n ^ 2 * (57 * L + 2) + 1) * I ≤ η + o + δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ K0]
    linarith
  linarith

/-- If nearly all of a state lies in one part, what is small in the whole is small in this part. -/
theorem close {x y o η : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (o0 : 0 ≤ o) (os : x * y ≤ o + η) (pr : 1 = y ^ 2 + η ^ 2) (η0 : 0 ≤ η) (far : o + η < 1 / 4) : x ≤ 4 / 3 * (o + η) := by
  have y34 : 3 / 4 ≤ y := by
    by_contra h
    rw [not_le] at h
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left y34 x0]

theorem quarter (G : ℝ) : 1 / (4 * (G ^ 2 + 1)) * G ^ 2 ≤ 1 / 4 := by
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg G]

end numbers

variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {ι : Type*} {u : ι → Q} {e : ι → ℝ}
variable {f : κ → ℝ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {g : κ → W →L[ℂ] W} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {T ε γ : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ}

/-- **The means of the state `p` are seen in the histories**, if the body is nearly in `p` in the whole: the mean of `X j` in `p`, weighted with the chance of the history `j`, is at most its mean in the history, up to the part of the whole in which the body is not in `p`. -/
theorem seen_sum (hE : Inside E) (M : Moving f R U g N s Φ T ε χ w ρ) (T0 : 0 ≤ T) (e0 : 0 ≤ ε) {p : Q} (one : ‖p‖ = 1) (X : J → Q →L[ℂ] Q) {b : ℝ} (b0 : 0 ≤ b) (hb : ∀ j, ‖X j‖ ≤ b) :
    ∑ j, ‖χ j‖ ^ 2 * ‖⟪p, X j p⟫_ℂ‖ ≤ ∑ j, ‖mean U (χ j) (beside (E (X j))) 0‖ + 3 * b * √(‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 + 2 * ε) := by
  have st := stays_near hE M one e0 le_rfl T0
  have each : ∀ j, ‖χ j‖ ^ 2 * ‖⟪p, X j p⟫_ℂ‖ ≤ ‖mean U (χ j) (beside (E (X j))) 0‖ + 3 * b * (‖other (fun X => beside (κ := κ) (E X)) p (U 0 (χ j))‖ * ‖χ j‖) := fun j => by
    have k := seen_near (hE.next (κ := κ)) one (hb j) (U 0 (χ j))
    rw [LinearIsometryEquiv.norm_map] at k
    exact k
  refine (Finset.sum_le_sum fun j _ => each j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left st (by positivity : 0 ≤ 3 * b)]

/-- **If the body is nearly in the state `p`, the light and the energy do hardly anything to the steps between the levels `F'` in `p`.** `ε₀` is the error of the histories as histories with one wave each, and `δ₁` bounds what is left of the other frequencies after the time `T`. -/
theorem steps (hu : Orthonormal ℂ u) (hE : Inside E) (free : Free E P R) (turns : Turns u e P) (feels : Feels E a g s) (cont : ∀ v, Continuous fun t => R t v) (M : Moving f R U g N s Φ T ε χ w ρ) {ε₀ : ℝ} (wav : Waves f R U g N s T ε₀ χ w ρ) (T0 : 0 < T) (e0 : 0 ≤ ε) (e0' : 0 ≤ ε₀) (sp : Spaced f s γ) {i : κ} (hi : i ∈ s) {G : ℝ} (G0 : 0 ≤ G) (aG : ∑ k ∈ s, ‖a k‖ ≤ G) {F' : Finset ι} {δ₁ : ℝ}
    (slk : ∀ (B C : W →L[ℂ] W) (v : ℝ), ‖B‖ ≤ 1 → ‖C‖ ≤ 2 * ‖energy u e F'‖ → 0 ≤ v → v ≤ f i → slack g s B C T ε₀ γ v < δ₁) {p : Q} (one : ‖p‖ = 1) {n m : ι} (hn : n ∈ F') (hm : m ∈ F') :
    ∑ j, ‖χ j‖ ^ 2 * ‖⟪p, acts (force a s f (f i) fun k => ρ j k * w j k) (hop u n m) p⟫_ℂ‖ ≤ 9 * (f i + 2 * ‖energy u e F'‖ + 4 * G) * √(‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 + 2 * ε) + δ₁ ∧
    ∑ j, ‖χ j‖ ^ 2 * ‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ ≤ 9 * (f i + 2 * ‖energy u e F'‖ + 4 * G) * √(‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 + 2 * ε) + δ₁ := by
  have fi : 0 < f i := sp.pos.trans_le (sp.high i hi)
  have h0 := norm_nonneg (energy u e F')
  have b1 := hop_small hu n m
  have sizeC : ‖Complex.I • acts (energy u e F') (hop u n m)‖ ≤ 2 * ‖energy u e F'‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (acts_norm _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_left b1 h0]
  have rate := rate_inside hE free (hop_rate hu turns hn hm)
  have calm := near_calm hE M one e0
  have bA : ∀ j, ‖acts (force a s f (f i) fun k => (ρ j k : ℂ) * w j k) (hop u n m)‖ ≤ f i + 2 * ‖energy u e F'‖ + 4 * G := fun j => by
    refine (acts_norm _ _).trans ?_
    have h1 := (force_small (s := s) (f := f) a (f i) (M.force_le j)).trans aG
    have h2 := mul_le_mul h1 b1 (norm_nonneg _) G0
    linarith
  have k1 := seen_sum hE M T0.le e0 one (fun j => acts (force a s f (f i) fun k => (ρ j k : ℂ) * w j k) (hop u n m)) (by positivity) bA
  have k2 := seen_sum hE M T0.le e0 one (fun _ => Complex.I • acts (energy u e F') (hop u n m)) (by positivity : 0 ≤ f i + 2 * ‖energy u e F'‖ + 4 * G) (fun _ => sizeC.trans (by linarith))
  obtain ⟨L, hL⟩ : ∃ L, L = f i + 2 * ‖energy u e F'‖ + 4 * G := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 + 2 * ε) := ⟨_, rfl⟩
  rw [← hL, ← hr] at k1 k2 ⊢
  rw [← hr] at calm
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have few : ∀ v, 0 ≤ v → v ≤ f i → ∀ t, 0 ≤ t → t ≤ T → stirred U g s χ (E (hop u n m)) (E (Complex.I • acts (energy u e F') (hop u n m))) v t ≤ 6 * r * L := fun v v0 vf t t0 tT => by
    refine (Eachbody.calm_rates hE feels calm _ _ v0 t0 tT).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 := load_le G0 aG b1 sizeC
    have h2 := mul_le_of_le_one_right v0 b1
    rw [hL]
    linarith
  have s1 := slk (E (hop u n m)) (E (Complex.I • acts (energy u e F') (hop u n m))) (f i) ((hE.small _).trans b1) ((hE.small _).trans sizeC) fi.le le_rfl
  have s2 := slk (E (hop u n m)) (E (Complex.I • acts (energy u e F') (hop u n m))) 0 ((hE.small _).trans b1) ((hE.small _).trans sizeC) le_rfl fi.le
  have l1 := mean_light hE feels wav cont T0 e0' rate sp hi (few (f i) fi.le le_rfl)
  have l2 := mean_alone wav cont T0 e0' rate sp (few 0 le_rfl fi.le)
  refine ⟨by linarith, ?_⟩
  have same : ∀ j, ‖χ j‖ ^ 2 * ‖⟪p, (Complex.I • acts (energy u e F') (hop u n m)) p⟫_ℂ‖ = ‖χ j‖ ^ 2 * ‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ := fun j => by
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, norm_mul, Complex.norm_I, one_mul]
  simp only [same] at k2
  linarith

omit [Countable κ] [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- **From the steps in `p` to the force.** `p'` is a state within the levels `F` close to `p`. If the operators `A j` and the energy do at most `Y` to each step between the levels `F'` in `p`, weighted with the chances of the histories, then the weighted sizes of the `A j` are small, as far as each `A j` is bounded below by what it does to `p'` (`fl`, which is `Leastlevels.floor`). -/
theorem weighed (hu : Orthonormal ℂ u) (one : ∑ j, ‖χ j‖ ^ 2 = 1) {F F' : Finset ι} (sub : F ⊆ F') {c₁ : ℝ} {A : J → Q →L[ℂ] Q} {p p' : Q} (p1 : ‖p‖ = 1) (p'1 : ‖p'‖ = 1) (p'F : within u F p' = p') (fl : ∀ j, c₁ * ‖A j‖ ≤ strike u F' (energy u e F) (A j) p') {L Y : ℝ} (hh : 2 * ‖energy u e F'‖ ≤ L) (hA : ∀ j, 4 * ‖A j‖ ≤ L)
    (H1 : ∀ n ∈ F', ∀ m ∈ F', ∑ j, ‖χ j‖ ^ 2 * ‖⟪p, acts (A j) (hop u n m) p⟫_ℂ‖ ≤ Y) (H2 : ∀ n ∈ F', ∀ m ∈ F', ∑ j, ‖χ j‖ ^ 2 * ‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ ≤ Y) :
    c₁ * ∑ j, ‖χ j‖ ^ 2 * ‖A j‖ ≤ (F'.card : ℝ) ^ 2 * (3 * Y + 4 * L * ‖p - p'‖) := by
  have d0 := norm_nonneg (p - p')
  have each : ∀ j, c₁ * ‖A j‖ ≤ ∑ n ∈ F', ∑ m ∈ F', (‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ + 2 * ‖⟪p, acts (A j) (hop u n m) p⟫_ℂ‖ + 4 * L * ‖p - p'‖) := fun j => by
    have k := (fl j).trans ((strike_same hu sub p'F e (A j)).le.trans (strike_le hu (within_more hu sub p'F) p'1 e (A j)))
    refine k.trans (Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_)
    have b1 := hop_small hu n m
    have m1 := moved p1 p'1 (acts (energy u e F') (hop u n m))
    have m2 := moved p1 p'1 (acts (A j) (hop u n m))
    have n1 : ‖acts (energy u e F') (hop u n m)‖ ≤ L := (acts_norm _ _).trans (by
      have := mul_le_of_le_one_right (norm_nonneg (energy u e F')) b1
      linarith)
    have n2 : 2 * ‖acts (A j) (hop u n m)‖ ≤ L := by
      have h1 := acts_norm (A j) (hop u n m)
      have h2 := mul_le_of_le_one_right (norm_nonneg (A j)) b1
      linarith [hA j]
    nlinarith [mul_le_mul_of_nonneg_right n1 d0, mul_le_mul_of_nonneg_right n2 d0]
  have sumj : c₁ * ∑ j, ‖χ j‖ ^ 2 * ‖A j‖ ≤ ∑ j, ‖χ j‖ ^ 2 * ∑ n ∈ F', ∑ m ∈ F', (‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ + 2 * ‖⟪p, acts (A j) (hop u n m) p⟫_ℂ‖ + 4 * L * ‖p - p'‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (each j) (sq_nonneg ‖χ j‖)
    linarith
  have swap : ∑ j, ‖χ j‖ ^ 2 * ∑ n ∈ F', ∑ m ∈ F', (‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ + 2 * ‖⟪p, acts (A j) (hop u n m) p⟫_ℂ‖ + 4 * L * ‖p - p'‖) = ∑ n ∈ F', ∑ m ∈ F', ∑ j, ‖χ j‖ ^ 2 * (‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ + 2 * ‖⟪p, acts (A j) (hop u n m) p⟫_ℂ‖ + 4 * L * ‖p - p'‖) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ => Finset.sum_comm)
  have inner : ∀ n ∈ F', ∀ m ∈ F', ∑ j, ‖χ j‖ ^ 2 * (‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ + 2 * ‖⟪p, acts (A j) (hop u n m) p⟫_ℂ‖ + 4 * L * ‖p - p'‖) ≤ 3 * Y + 4 * L * ‖p - p'‖ := fun n hn m hm => by
    have e : ∑ j, ‖χ j‖ ^ 2 * (‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ + 2 * ‖⟪p, acts (A j) (hop u n m) p⟫_ℂ‖ + 4 * L * ‖p - p'‖) = ∑ j, ‖χ j‖ ^ 2 * ‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ + 2 * ∑ j, ‖χ j‖ ^ 2 * ‖⟪p, acts (A j) (hop u n m) p⟫_ℂ‖ + (∑ j, ‖χ j‖ ^ 2) * (4 * L * ‖p - p'‖) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, one]
    linarith [H1 n hn m hm, H2 n hn m hm]
  refine sumj.trans (swap.le.trans ((Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => inner n hn m hm).trans (le_of_eq ?_)))
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- The intensity of the light at the body is at most the square of the size of the interaction. -/
theorem lit_small (hE : Inside E) {G : ℝ} (aG : ∑ k ∈ s, ‖a k‖ ≤ G) (one : ‖Φ‖ = 1) (v : ℝ) : intensity E a N s f v Φ ≤ G ^ 2 := by
  rw [intensity]
  refine pow_le_pow_left₀ (norm_nonneg _) ((felt_small _ N _ Φ).trans ?_) 2
  rw [one, mul_one]
  exact ((Finset.sum_le_sum fun k _ => hE.small _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _)).trans aG

/-- **The intensity of the light at the body is the mean size of the classical force in the histories**, up to the error of the histories. `lit` says that the light acts as strongly in the histories as in the state (`Howstrong.moving_strong`). -/
theorem lit_le (hE : Inside E) (hU : Evolves (law f R) U fun _ => glow g N s) (M : Moving f R U g N s Φ T ε χ w ρ) (T0 : 0 ≤ T) (e0 : 0 ≤ ε) {G : ℝ} (G0 : 0 ≤ G) (aG : ∑ k ∈ s, ‖a k‖ ≤ G) (v : ℝ)
    (lit : ∀ S ⊆ s, ∀ m : κ → W →L[ℂ] W, ∑ k ∈ S, ‖m k‖ ≤ G → |∑ j, ‖felt m N S (χ j)‖ ^ 2 - ‖felt m N S Φ‖ ^ 2| ≤ ε) :
    intensity E a N s f v Φ ≤ G * ∑ j, ‖χ j‖ ^ 2 * ‖force a s f v fun k => ρ j k * w j k‖ + (1 + 4 * G ^ 2) * ε := by
  rw [intensity]
  simp only [force]
  obtain ⟨S, hS⟩ : ∃ S, S = s.filter fun k => f k = v := ⟨_, rfl⟩
  rw [← hS]
  have sub : S ⊆ s := by rw [hS]; exact Finset.filter_subset _ _
  have MG : ∑ k ∈ S, ‖E (a k)‖ ≤ G := ((Finset.sum_le_sum fun k _ => hE.small _).trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => norm_nonneg _)).trans aG
  have ρ1 : ∀ j k, |ρ j k| ≤ 1 := fun j k => abs_le.mpr ⟨by linarith [(M.strengths j k).1], (M.strengths j k).2⟩
  have zh : ∀ k ∈ s, ∑ j, ‖hand k (χ j) - w j k • χ j‖ ^ 2 ≤ ε ^ 2 := fun k hk => by
    have h := M.goes 0 le_rfl T0 k hk
    simpa only [hU.start, hand_after] using h
  have zd : ∀ k ∈ s, ∑ j, ‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ ^ 2 ≤ ε ^ 2 := fun k hk => by
    have h := M.keeps 0 le_rfl T0 k hk
    simpa only [hU.start, dim_after] using h
  have near := felt_near (N := N) (fun k => E (a k)) sub e0 MG ρ1 zh zd
  have FE : ∀ j, ∑ k ∈ S, ((ρ j k : ℂ) * w j k) • E (a k) = E (∑ k ∈ S, ((ρ j k : ℂ) * w j k) • a k) := fun j => (Bodylight.total hE S _ a).symm
  simp only [FE] at near
  have AG : ∀ j, ‖∑ k ∈ S, ((ρ j k : ℂ) * w j k) • a k‖ ≤ G := fun j => by
    have h := (force_small (s := s) (f := f) a v (M.force_le j)).trans aG
    rw [force, ← hS] at h
    exact h
  have cap : ∀ X : J → Field κ W, (∀ j, ‖X j‖ ≤ G * ‖χ j‖) → ∑ j, ‖X j‖ ^ 2 ≤ G ^ 2 := fun X hX => by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hX j) 2).trans_eq ?_
    simp only [mul_pow]
    rw [← Finset.mul_sum, M.chances, mul_one]
  have c1 := cap (fun j => felt (fun k => E (a k)) N S (χ j)) fun j => (felt_small _ N S _).trans (mul_le_mul_of_nonneg_right MG (norm_nonneg _))
  have c2 := cap (fun j => beside (κ := κ) (E (∑ k ∈ S, ((ρ j k : ℂ) * w j k) • a k)) (χ j)) fun j => ((beside (κ := κ) (E _)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((Atomlight.beside_norm _).trans ((hE.small _).trans (AG j))) (norm_nonneg _))
  have sn := sizes_near G0 (by positivity) c1 c2 near
  have last : ∑ j, ‖beside (κ := κ) (E (∑ k ∈ S, ((ρ j k : ℂ) * w j k) • a k)) (χ j)‖ ^ 2 ≤ G * ∑ j, ‖χ j‖ ^ 2 * ‖∑ k ∈ S, ((ρ j k : ℂ) * w j k) • a k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have a1 : ‖beside (κ := κ) (E (∑ k ∈ S, ((ρ j k : ℂ) * w j k) • a k)) (χ j)‖ ≤ ‖∑ k ∈ S, ((ρ j k : ℂ) * w j k) • a k‖ * ‖χ j‖ := ((beside (κ := κ) (E _)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((Atomlight.beside_norm _).trans (hE.small _)) (norm_nonneg _))
    have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    have a3 := mul_le_mul_of_nonneg_right (AG j) (mul_nonneg (norm_nonneg (∑ k ∈ S, ((ρ j k : ℂ) * w j k) • a k)) (sq_nonneg ‖χ j‖))
    nlinarith
  have l1 := (abs_le.mp (lit S sub (fun k => E (a k)) MG)).1
  have l2 := (abs_le.mp sn).2
  nlinarith

/-- **The theorem for given histories.** `F'`, `c₁` and `fl` are those of `Leastlevels.floor`, the histories `χ` are those of `Howstrong.moving_strong` with the error `ε`, and `slk` is `Restless.no_slack`. -/
theorem core (hu : Orthonormal ℂ u) (sp : Spaced f s γ) {i : κ} (hi : i ∈ s) {G : ℝ} (G0 : 0 ≤ G) (aG : ∑ k ∈ s, ‖a k‖ ≤ G) {F F' : Finset ι} (sub : F ⊆ F') {c₁ : ℝ} (c0 : 0 < c₁)
    (fl : ∀ q : Q, ‖q‖ = 1 → within u F q = q → ∀ z : κ → ℂ, (∀ k, ‖z k‖ ≤ 1) → c₁ * ‖force a s f (f i) z‖ ≤ strike u F' (energy u e F) (force a s f (f i) z) q)
    (hE : Inside E) (free : Free E P R) (turns : Turns u e P) (feels : Feels E a g s) (cont : ∀ v, Continuous fun t => R t v) (hU : Evolves (law f R) U fun _ => glow g N s) (one : ‖Φ‖ = 1) (M : Moving f R U g N s Φ T ε χ w ρ)
    (lit : ∀ S ⊆ s, ∀ m : κ → W →L[ℂ] W, ∑ k ∈ S, ‖m k‖ ≤ G → |∑ j, ‖felt m N S (χ j)‖ ^ 2 - ‖felt m N S Φ‖ ^ 2| ≤ ε) {ε₀ δ : ℝ} (T0 : 0 < T) (ε0 : 0 < ε) (εε₀ : ε ≤ ε₀) (δ0 : 0 < δ)
    (slk : ∀ (B C : W →L[ℂ] W) (v : ℝ), ‖B‖ ≤ 1 → ‖C‖ ≤ 2 * ‖energy u e F'‖ → 0 ≤ v → v ≤ f i → slack g s B C T ε₀ γ v < δ / 3) (e1 : ε ≤ δ ^ 2 / 18) (e2 : c₁ * (1 + 4 * G ^ 2) * ε ≤ δ / 3) {p : Q} (p1 : ‖p‖ = 1) :
    min (c₁ / (G * (F'.card : ℝ) ^ 2 * (57 * (f i + 2 * ‖energy u e F'‖ + 4 * G) + 2) + 1)) (1 / (4 * (G ^ 2 + 1))) * intensity E a N s f (f i) Φ - δ - ‖beside (κ := κ) (E (1 - within u F)) Φ‖ ≤ ‖other (fun X => beside (κ := κ) (E X)) p Φ‖ := by
  have fi : 0 < f i := sp.pos.trans_le (sp.high i hi)
  have hF := hE.next (κ := κ)
  have IG := lit_small (N := N) (f := f) hE aG one (f i)
  have I0 : 0 ≤ intensity E a N s f (f i) Φ := by rw [intensity]; positivity
  have li := lit_le hE hU M T0.le ε0.le G0 aG (f i) lit
  have os : ‖p - within u F p‖ * ‖beside (κ := κ) (E (step p p)) Φ‖ ≤ ‖beside (κ := κ) (E (1 - within u F)) Φ‖ + ‖other (fun X => beside (κ := κ) (E X)) p Φ‖ := by
    have h := out_small hF p1 (without_small hu F) Φ
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at h
    exact h
  have pr : 1 = ‖beside (κ := κ) (E (step p p)) Φ‖ ^ 2 + ‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 := by
    have h := parts hF p1 Φ
    rw [one, one_pow] at h
    exact h
  have st : ∀ n ∈ F', ∀ m ∈ F', ∑ j, ‖χ j‖ ^ 2 * ‖⟪p, acts (force a s f (f i) fun k => ρ j k * w j k) (hop u n m) p⟫_ℂ‖ ≤ 9 * (f i + 2 * ‖energy u e F'‖ + 4 * G) * √(‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 + 2 * ε) + δ / 3 ∧
      ∑ j, ‖χ j‖ ^ 2 * ‖⟪p, acts (energy u e F') (hop u n m) p⟫_ℂ‖ ≤ 9 * (f i + 2 * ‖energy u e F'‖ + 4 * G) * √(‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 + 2 * ε) + δ / 3 := fun n hn m hm =>
    steps hu hE free turns feels cont M ((waves M).weaker le_rfl ε0.le εε₀) T0 ε0.le (ε0.le.trans εε₀) sp hi G0 aG slk p1 hn hm
  have AG : ∀ j, ‖force a s f (f i) fun k => (ρ j k : ℂ) * w j k‖ ≤ G := fun j => (force_small (s := s) (f := f) a (f i) (M.force_le j)).trans aG
  have h0 := norm_nonneg (energy u e F')
  obtain ⟨L, hL⟩ : ∃ L, L = f i + 2 * ‖energy u e F'‖ + 4 * G := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = ‖other (fun X => beside (κ := κ) (E X)) p Φ‖ := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = ‖beside (κ := κ) (E (1 - within u F)) Φ‖ := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = intensity E a N s f (f i) Φ := ⟨_, rfl⟩
  rw [← hη, ← ho] at os
  rw [← hη] at pr
  rw [← hη, ← hL] at st
  rw [← hI] at IG I0 li
  rw [← hη, ← ho, ← hI, ← hL]
  have L0 : 0 < L := by rw [hL]; positivity
  have η0 : 0 ≤ η := by rw [hη]; exact norm_nonneg _
  have o0 : 0 ≤ o := by rw [ho]; exact norm_nonneg _
  by_cases far : 1 / 4 ≤ o + η
  · have h1 := mul_le_mul (min_le_right (c₁ / (G * (F'.card : ℝ) ^ 2 * (57 * L + 2) + 1)) (1 / (4 * (G ^ 2 + 1)))) IG I0 (by positivity : (0 : ℝ) ≤ 1 / (4 * (G ^ 2 + 1)))
    have h2 := quarter G
    linarith
  rw [not_le] at far
  have rr := close (norm_nonneg (p - within u F p)) (norm_nonneg (beside (κ := κ) (E (step p p)) Φ)) o0 os pr η0 far
  obtain ⟨p', p'1, p'F, pd⟩ := back_within hu F p1 (by linarith)
  have d3 : ‖p - p'‖ ≤ 3 * (o + η) := by linarith
  have wd := weighed (e := e) (L := L) hu M.chances sub p1 p'1 p'F (A := fun j => force a s f (f i) fun k => (ρ j k : ℂ) * w j k) (fun j => fl p' p'1 p'F (fun k => (ρ j k : ℂ) * w j k) (M.force_le j)) (by rw [hL]; linarith) (fun j => by rw [hL]; linarith [AG j]) (fun n hn m hm => (st n hn m hm).1) (fun n hn m hm => (st n hn m hm).2)
  have key := count c0 G0 L0 η0 o0 δ0 wd li d3 e1 e2
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (c₁ / (G * (F'.card : ℝ) ^ 2 * (57 * L + 2) + 1)) (1 / (4 * (G ^ 2 + 1)))) I0
  linarith

variable [DecidableEq κ]

/-- **A body with infinitely many levels in strong light has no state of its own**, in any state of the whole that never changes. The levels `u n` of the body are orthonormal and total, and the level `n` has the energy `e n`. The energies need not be bounded. `F` is a finite set of levels in which light with the frequency of the wave `i` leaves no state alone, unless it has no force on the body (`Leastlevels.Wakes`). Then there is a number `c > 0` with the following property. For every error `δ` there is a number `N₀` of quanta. Take any whole of which the body is a part (`Inside`), in which the body alone turns each level at its energy (`Free`, `Turns`), and in which only `a k` acts on the body when a quantum is taken out of the wave `k` (`Feels`). Take any state `Φ` of the whole that never changes, with the waves measured in units of at least `N₀` quanta. Then for every state `p` of the body, the part of `Φ` in which the body is not in `p` has at least the length `c` times the intensity of this light at the body, up to `δ` and up to the length of the part of `Φ` in which the body is outside the levels `F`. -/
theorem no_level_state (pos : ∀ k ∈ s, 0 < f k) (hu : Orthonormal ℂ u) (total : ∀ x : Q, (∀ n, ⟪u n, x⟫_ℂ = 0) → x = 0) (e : ι → ℝ) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) {F : Finset ι} (wakes : Wakes u e a s f (f i) F) {G : ℝ} (G0 : 0 ≤ G) (aG : ∑ k ∈ s, ‖a k‖ ≤ G) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
      Inside E → Free E P R → Turns u e P → Feels E a g s → (∀ v, Continuous fun t => R t v) → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∀ p : Q, ‖p‖ = 1 → c * intensity E a N s f (f i) Φ - δ - ‖beside (κ := κ) (E (1 - within u F)) Φ‖ ≤ ‖other (fun X => beside (κ := κ) (E X)) p Φ‖ := by
  obtain ⟨γ, sp⟩ := spaced_there s pos
  obtain ⟨F', sub, c₁, c0, fl⟩ := floor hu total wakes
  have fi : 0 < f i := pos i hi
  have K0 : 0 < G * (F'.card : ℝ) ^ 2 * (57 * (f i + 2 * ‖energy u e F'‖ + 4 * G) + 2) + 1 := by positivity
  refine ⟨min (c₁ / (G * (F'.card : ℝ) ^ 2 * (57 * (f i + 2 * ‖energy u e F'‖ + 4 * G) + 2) + 1)) (1 / (4 * (G ^ 2 + 1))), lt_min (div_pos c0 K0) (by positivity), fun δ δ0 => ?_⟩
  obtain ⟨T, ε₀, T0, ε₀0, -, small⟩ := no_slack (κ := κ) (W := W) G0 zero_le_one (by positivity : 0 ≤ 2 * ‖energy u e F'‖) fi.le sp.pos (by positivity : 0 < δ / 3)
  obtain ⟨ε, ε0, εε₀, e1, e2⟩ := errors ε₀0 δ0 (by positivity : 0 < c₁ * (1 + 4 * G ^ 2))
  obtain ⟨N₀, all⟩ := moving_strong (κ := κ) (W := W) T0.le G0 ε0
  refine ⟨N₀, fun E P R g U N Φ hE free turns feels cont hG hU one rest big p p1 => ?_⟩
  obtain ⟨J, _, χ, w, ρ, M, -, -, lit⟩ := all f R U g N s Φ hU one rest big hG
  exact core hu sp hi G0 aG sub c0 fl hE free turns feels cont hU one M lit T0 ε0 εε₀ δ0 (fun B C v hB hC v0 vf => small g s B C v hG hB hC v0 vf) e1 e2 p1

#print axioms errors
#print axioms count
#print axioms close
#print axioms quarter
#print axioms seen_sum
#print axioms steps
#print axioms weighed
#print axioms lit_small
#print axioms lit_le
#print axioms core
#print axioms no_level_state
end Nostate
