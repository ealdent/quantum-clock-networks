import Separateanswers
import Separatepackets
import Separatehistories
import Mostgood

/- **Different histories in one state exclude each other, and their weights add like chances.**

A state without time is asked with packets, each at a start of a history: a place and a momentum of the heavy variables. `Mostgood` and `Anystart` show that nearly all of the weight of a state lies at starts of histories along which the content follows Schrödinger's equation. This leaves a question open. Do different histories in the same state disturb each other? If one asks whether it is history 1 or history 2, do the chances add, or is there a further term? For answers that exclude each other exactly the chances add by the rules of quantum theory. Two packets never exclude each other exactly. Here it is shown that they do so up to a small number, if the two starts differ by a fixed distance.

**What is proved.** `M₀` is a symmetric width with a positive imaginary part, as in `Mostgood`. All numbers are the same for all states.
1. `overlap`: two packets at starts with the distance `d`, in place and momentum together, have at most the part `C / (√K d)` in common, for every `K ≥ 1`.
2. `starts_add`: take finitely many starts `F`, each two of which have at least the distance `d`, and any state. Let `(|F| - 1) C / (√K d) ≤ σ < 1`. The largest part of the state that answers to all these questions can account for together lies between `1 - σ` and `1 / (1 - σ)` times the sum of the weights (`heft`), divided by the sum `mass` of the square of one packet. After the answer yes to one start, each other one gets an answer of at most `C / (√K d)` times its length.
3. `starts_limit`: for any number of starts, any distance and any allowed error this holds for all large `K`. The further term goes to zero, for every state.
4. `histories_add`: the same at each later moment. Take finitely many histories of one smooth law with different starts, each with its own packet, whose width changes along the history. Then for all large `K`, at all moments up to `T` and for every state, the parts add up to the chosen error.

In plain words: in every state, "history 1" and "history 2" are answers that exclude each other as soon as the two starts differ by a fixed amount in place or in momentum and `K` is large. The chance of "1 or 2" is then the chance of 1 plus the chance of 2. The content takes no part in this.

**How this applies to `Anystart.every_start_tells_time`.** Take any finitely many good starts from the set `G` of that theorem, each two of which have at least the distance `d`. Their weights, divided by `mass K R M₀`, are the parts of the state for answers that exclude each other up to a small term. The state there is continuous, so `starts_limit` can be used. The link is not written as a theorem.

**What this does not show.** Two histories at the same place with nearly the same momentum do disturb each other. The starts of the grid in `Anystart` have neighbours at the distance `1 / √K` in place and `π / (2 R K)` in momentum. For these nothing is shown, so the sum over the whole grid is not a sum of chances of answers that exclude each other. The packets are put in as the way to ask, and the state does not choose them. The weight is measured with the sum of `‖Ψ‖²` over the heavy variables in `B`, which depends on the variables and is not a probability that stays the same in time. Nothing chooses one history. In `histories_add` one moment is looked at at a time. Questions at different moments, one after the other, are not compared, and neither is a later question that does not ask for the history. For these the chances need not add, unless something keeps a record of the history (decoherence). Nothing is shown about this here. How large `K` has to be there depends on the histories and is not computed. -/
namespace Separately
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Movingwave Goodwave Historywave Anylaw Anyhistory Anyevolution Manystarts Manytones Mostgood Separateanswers Separatepackets

variable {ι : Type*} [Fintype ι] {α : Type*}

/-- **The packet at the start** `z`, a place and a momentum. -/
noncomputable def ask (K R : ℝ) (M₀ : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) → ℂ := packet K R (fun _ => z.1) (fun _ => z.2) (fun _ => M₀) (fun _ => 1) (fun _ => 0) 0

/-- Every packet is, up to a number, a packet at a start. -/
theorem packet_look (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) (q : ι → ℝ) :
    (starRingEnd ℂ) (packet K R q₀ p M c A s q) = ((starRingEnd ℂ) (c s) * Complex.exp (((-(K * A s) : ℝ) : ℂ) * Complex.I)) * look K R (M s) (q₀ s, p s) q := by
  have e : Complex.exp (-(Complex.I * K * phase (A s) (p s) (bar (M s)) (q - q₀ s))) = Complex.exp (((-(K * A s) : ℝ) : ℂ) * Complex.I) * Complex.exp (-(Complex.I * K * phase 0 (p s) (bar (M s)) (q - q₀ s))) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [phase]
    push_cast
    ring
  rw [mirror, look]
  change wave K R _ (A s) (p s) (bar (M s)) (q - q₀ s) = _
  rw [wave, wave, e]
  ring

theorem number_size (K a : ℝ) (c : ℂ) : ‖(starRingEnd ℂ) c * Complex.exp (((-(K * a) : ℝ) : ℂ) * Complex.I)‖ = ‖c‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, RCLike.norm_conj]

theorem ask_look (K R : ℝ) (M₀ : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) (q : ι → ℝ) : (starRingEnd ℂ) (ask K R M₀ z q) = 1 * look K R M₀ z q := by
  rw [ask, packet_look]; simp

/-- The square of the packet at a start, added up, is the same for all starts. -/
theorem ask_mass (K R : ℝ) (M₀ : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) : ∫ q, ‖ask K R M₀ z q‖ ^ 2 = mass K R M₀ := by
  rw [← look_mass K R M₀ z]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only
  rw [← RCLike.norm_conj, ask_look, one_mul]

/-- The number in the bounds: it depends on the number of variables, on `R` and on the bounds for the widths. -/
noncomputable def rate (ι : Type*) [Fintype ι] (R μ b : ℝ) : ℝ := √(8 * Fintype.card ι * size (Fintype.card ι) R μ b)

section
variable [DecidableEq ι] {K R μ b d : ℝ}

/-- **Packets at starts with a distance nearly exclude each other.** -/
theorem exclude (K1 : 1 ≤ K) (R0 : 0 < R) (μ0 : 0 < μ) (d0 : 0 < d) {F : Finset α} {g : α → (ι → ℝ) → ℂ} {u : α → ℂ} {M : α → ι → ι → ℂ} {z : α → (ι → ℝ) × (ι → ℝ)} (hg : ∀ j ∈ F, ∀ q, (starRingEnd ℂ) (g j q) = u j * look K R (M j) (z j) q)
    (u0 : ∀ j ∈ F, u j ≠ 0) (w : ∀ j ∈ F, Width μ b (M j)) (sep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → d ^ 2 ≤ apart (z i) (z j)) {B : Set (ι → ℝ)} (inside : ∀ j ∈ F, ∀ q, far (q - (z j).1) ≤ R ^ 2 → q ∈ B) :
    Exclude B F g (fun j => ‖u j‖ ^ 2 * mass K R (M j)) (rate ι R μ b / (√K * d)) := by
  have K0 : 0 < K := by linarith
  have hg' : ∀ j ∈ F, ∀ q, g j q = (starRingEnd ℂ) (u j * look K R (M j) (z j) q) := fun j hj q => by rw [← hg j hj q, Complex.conj_conj]
  refine ⟨fun j hj => ?_, fun j hj q hq => ?_, fun j hj => ?_, fun j hj => ?_, fun i hi j hj ij => ?_⟩
  · rw [funext (hg' j hj)]
    exact Complex.continuous_conj.comp (continuous_const.mul (look_cont K R (M j) (z j)))
  · rw [hg' j hj, look_out R0 K (M j) (z j) (not_le.mp fun h => hq (inside j hj q h)).le]; simp
  · rw [← look_mass K R (M j) (z j), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only
    rw [hg' j hj, RCLike.norm_conj, norm_mul, mul_pow]
  · exact mul_pos (pow_pos (norm_pos_iff.mpr (u0 j hj)) 2) (mass_pos K R0 _)
  · have m := (mass_pos K R0 (M i)).le
    have m' := (mass_pos K R0 (M j)).le
    have S0 : 0 ≤ 8 * Fintype.card ι * size (Fintype.card ι) R μ b := mul_nonneg (by positivity) (size_pos _ R0 μ0 b).le
    have e : ∫ q, (starRingEnd ℂ) (g i q) * g j q = u i * (starRingEnd ℂ) (u j) * common K R (M i) (M j) (z i) (z j) := by
      rw [common, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun q => ?_)
      simp only
      rw [hg i hi, hg' j hj, map_mul]
      ring
    have l := (mul_le_mul_of_nonneg_right (sep i hi j hj ij) (sq_nonneg _)).trans (little K1 R0 μ0 (w i hi) (w j hj) (z i) (z j))
    have f : ‖common K R (M i) (M j) (z i) (z j)‖ ≤ rate ι R μ b / (√K * d) * (√(mass K R (M i)) * √(mass K R (M j))) := by
      refine abs_le_of_sq_le_sq' ?_ (by unfold rate; positivity) |>.2
      rw [mul_pow, div_pow, mul_pow, mul_pow, rate, Real.sq_sqrt S0, Real.sq_sqrt K0.le, Real.sq_sqrt m, Real.sq_sqrt m']
      have h : 8 * Fintype.card ι * size (Fintype.card ι) R μ b / (K * d ^ 2) * (mass K R (M i) * mass K R (M j)) = 8 * Fintype.card ι * size (Fintype.card ι) R μ b / K * (mass K R (M i) * mass K R (M j)) / d ^ 2 := by field_simp
      rw [h, le_div_iff₀ (by positivity)]
      linarith
    rw [e, norm_mul, norm_mul, RCLike.norm_conj, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    refine (mul_le_mul_of_nonneg_left f (by positivity)).trans_eq ?_
    ring

omit [DecidableEq ι] in
/-- A width as in `Mostgood` has bounds. -/
theorem width_of {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) : ∃ μ b, 0 < μ ∧ Width μ b M₀ := by
  obtain ⟨μ, μ0, h⟩ := hold_low wide
  refine ⟨μ, ∑ i, ∑ j, ‖M₀ i j‖, μ0, even₀, h, fun i j => ?_⟩
  exact (Finset.single_le_sum (f := fun j => ‖M₀ i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖M₀ i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [DecidableEq ι] in
theorem said_begun (K R : ℝ) (M₀ : ι → ι → ℂ) (Ψ : (ι → ℝ) → W) (z : (ι → ℝ) × (ι → ℝ)) : said (ask K R M₀ z) Ψ = begun K R M₀ Ψ z.1 z.2 [] := by
  rw [begun, Anypart.beside_nil]; rfl

/-- The overlap of two packets at starts with the distance `d`. -/
theorem overlap {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ d, 0 < d → ∀ z z' : (ι → ℝ) × (ι → ℝ), d ^ 2 ≤ far (z.1 - z'.1) + far (z.2 - z'.2) → ‖∫ q, (starRingEnd ℂ) (ask K R M₀ z q) * ask K R M₀ z' q‖ ≤ C / (√K * d) * ∫ q, ‖ask K R M₀ z q‖ ^ 2 := by
  classical
  obtain ⟨μ, b, μ0, w⟩ := width_of even₀ wide
  refine ⟨rate ι R μ b, Real.sqrt_nonneg _, fun K K1 d d0 z z' h => ?_⟩
  have ne : z ≠ z' := fun e => by
    rw [e, sub_self, sub_self] at h
    simp only [far, Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero] at h
    exact absurd h (not_le.mpr (by positivity))
  have e := exclude K1 R0 μ0 d0 (F := {z, z'}) (g := ask K R M₀) (u := fun _ => 1) (M := fun _ => M₀) (z := id) (b := b) (fun j _ q => ask_look K R M₀ j q) (fun _ _ => one_ne_zero) (fun _ _ => w)
    (fun i hi j hj ij => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl ij
      · exact h
      · rw [apart_comm]; exact h
      · exact absurd rfl ij) (B := univ) fun _ _ _ _ => mem_univ _
  have f := e.few z (by simp) z' (by simp) ne
  simp only [norm_one, one_pow, one_mul, Real.mul_self_sqrt (mass_pos K R0 M₀).le] at f
  rw [ask_mass]
  exact f
/-- **The chances of different starts add, in every state.** `M₀` is the width of the packets, as in `Mostgood`. There is a number `C` that depends only on the number of variables, on `R` and on `M₀`. Let `K ≥ 1`, and let `F` be any finitely many starts, each two of which have at least the distance `d`, in place and momentum together. Let `σ < 1` be at least `(|F| - 1) C / (√K d)`. Let `B` be a closed and bounded set that contains the balls with the radius `R` around the places of these starts. Then for every state `Ψ`:
1. No answers `w` to the questions in `F` account for more of the state in `B` than `1 / (1 - σ)` times the sum of the weights, divided by the mass of a packet.
2. The answers that the state gives account for at least `1 - σ` times this sum.
3. After the answer yes to the question `z`, this question gets the same answer again, and any other question of `F` gets an answer of at most `C / (√K d)` times its length. -/
theorem starts_add [CompleteSpace W] {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ d, 0 < d → ∀ F : Finset ((ι → ℝ) × (ι → ℝ)), (∀ z ∈ F, ∀ z' ∈ F, z ≠ z' → d ^ 2 ≤ far (z.1 - z'.1) + far (z.2 - z'.2)) →
      ∀ σ, ((F.card : ℝ) - 1) * (C / (√K * d)) ≤ σ → σ < 1 → ∀ B : Set (ι → ℝ), IsCompact B → (∀ z ∈ F, ∀ q, far (q - z.1) ≤ R ^ 2 → q ∈ B) → ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ B →
        Exclude B F (ask K R M₀) (fun _ => mass K R M₀) (C / (√K * d)) ∧
        (∀ w, part B F (ask K R M₀) Ψ w ≤ 1 / (1 - σ) * ∑ z ∈ F, heft K R M₀ Ψ z / mass K R M₀) ∧
        (1 - σ) * ∑ z ∈ F, heft K R M₀ Ψ z / mass K R M₀ ≤ part B F (ask K R M₀) Ψ (fun z => (((mass K R M₀)⁻¹ : ℝ) : ℂ) • begun K R M₀ Ψ z.1 z.2 []) ∧
        ∀ z ∈ F, ∀ x : W, begun K R M₀ (fun q => ask K R M₀ z q • (((mass K R M₀)⁻¹ : ℝ) : ℂ) • x) z.1 z.2 [] = x ∧
          ∀ z' ∈ F, z' ≠ z → ‖begun K R M₀ (fun q => ask K R M₀ z q • (((mass K R M₀)⁻¹ : ℝ) : ℂ) • x) z'.1 z'.2 []‖ ≤ C / (√K * d) * ‖x‖ := by
  obtain ⟨μ, b, μ0, w⟩ := width_of even₀ wide
  refine ⟨rate ι R μ b, Real.sqrt_nonneg _, fun K K1 d d0 F sep σ hσ σ1 B Bc inside Ψ cΨ => ?_⟩
  have m0 := mass_pos K R0 M₀
  have s0 : 0 ≤ rate ι R μ b / (√K * d) := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have e := exclude K1 R0 μ0 d0 (F := F) (g := ask K R M₀) (u := fun _ => 1) (M := fun _ => M₀) (z := id) (b := b) (fun j _ q => ask_look K R M₀ j q) (fun _ _ => one_ne_zero) (fun _ _ => w) sep inside
  simp only [norm_one, one_pow, one_mul] at e
  have l := part_le Bc e s0 hσ σ1 cΨ
  have l' := le_part Bc e s0 hσ cΨ
  simp only [said_begun] at l l'
  refine ⟨e, l, l', fun z hz x => ?_⟩
  have a := after e hz x
  simp only [said_begun] at a
  refine ⟨a.1, fun z' hz' ne => ?_⟩
  have h := a.2 z' hz' ne
  rw [mul_div_assoc'] at h
  exact (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr m0)).mp h

omit [DecidableEq ι] in
/-- From the two bounds to one small relative error. -/
theorem close {σ ε S m : ℝ} (S0 : 0 ≤ S) (ε0 : 0 < ε) (hσ : σ ≤ ε / (1 + ε)) (h : (1 - σ) * S ≤ m) (h' : m ≤ 1 / (1 - σ) * S) : |m - S| ≤ ε * S := by
  have e : 1 / (1 + ε) = 1 - ε / (1 + ε) := by field_simp; ring
  have p : 1 / (1 + ε) ≤ 1 - σ := by linarith
  have a : 1 / (1 - σ) ≤ 1 + ε := by
    have := one_div_le_one_div_of_le (by positivity) p
    rwa [one_div_one_div] at this
  have b : ε / (1 + ε) ≤ ε := div_le_self ε0.le (by linarith only [ε0])
  have a' := mul_le_mul_of_nonneg_right a S0
  have b' := mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 1 - σ) S0
  rw [abs_le]
  constructor <;> linarith

omit [DecidableEq ι] in
/-- For large `K` the error is as small as one likes. -/
theorem large {C d ε : ℝ} (d0 : 0 < d) (ε0 : 0 < ε) (N : ℕ) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → (N + 1 : ℝ) * (C / (√K * d)) ≤ ε := by
  refine ⟨max 1 (((N + 1) * C / (d * ε)) ^ 2), le_max_left _ _, fun K hK => ?_⟩
  have K1 : 1 ≤ K := (le_max_left _ _).trans hK
  have r : (N + 1) * C / (d * ε) ≤ √K := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hK)
  have k : 0 < √K := Real.sqrt_pos.mpr (by linarith)
  rw [div_le_iff₀ (by positivity)] at r
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

/-- **The interference of different starts goes to zero.** Choose the number `N` of starts, their distance `d` and the allowed error `ε`. For all large `K`, for any at most `N` starts with this distance and for every state, the largest part of the state that all answers together can account for is the sum of the largest parts for each start alone, up to the relative error `ε`. The part for one start alone is its weight divided by the mass of a packet. After the answer yes to one start, each other one gets an answer of at most `ε` times its length. How large `K` has to be does not depend on the state or on which starts are taken. -/
theorem starts_limit [CompleteSpace W] {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (R0 : 0 < R) (N : ℕ) {d ε : ℝ} (d0 : 0 < d) (ε0 : 0 < ε) :
    ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ F : Finset ((ι → ℝ) × (ι → ℝ)), F.card ≤ N → (∀ z ∈ F, ∀ z' ∈ F, z ≠ z' → d ^ 2 ≤ far (z.1 - z'.1) + far (z.2 - z'.2)) →
      ∀ B : Set (ι → ℝ), IsCompact B → (∀ z ∈ F, ∀ q, far (q - z.1) ≤ R ^ 2 → q ∈ B) → ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ B →
        |most B F (ask K R M₀) Ψ - ∑ z ∈ F, most B {z} (ask K R M₀) Ψ| ≤ ε * ∑ z ∈ F, most B {z} (ask K R M₀) Ψ ∧
        (∀ z ∈ F, most B {z} (ask K R M₀) Ψ = heft K R M₀ Ψ z / mass K R M₀) ∧
        ∀ z ∈ F, ∀ z' ∈ F, z' ≠ z → ∀ x : W, ‖begun K R M₀ (fun q => ask K R M₀ z q • (((mass K R M₀)⁻¹ : ℝ) : ℂ) • x) z'.1 z'.2 []‖ ≤ ε * ‖x‖ := by
  obtain ⟨C, C0, h⟩ := starts_add (W := W) even₀ wide R0
  obtain ⟨K₀, K1, hK₀⟩ := large d0 (show 0 < ε / (1 + ε) by positivity) N
  refine ⟨K₀, K1, fun K hK F hF sep B Bc inside Ψ cΨ => ?_⟩
  have s0 : 0 ≤ C / (√K * d) := by positivity
  have n : (F.card : ℝ) ≤ N := by exact_mod_cast hF
  have big := hK₀ K hK
  have σ1 : ε / (1 + ε) < 1 := by rw [div_lt_one (by positivity)]; linarith only [ε0]
  have hσ : ((F.card : ℝ) - 1) * (C / (√K * d)) ≤ ε / (1 + ε) := (mul_le_mul_of_nonneg_right (by linarith only [n]) s0).trans big
  obtain ⟨e, -, -, gone⟩ := h K (K1.trans hK) d d0 F sep _ hσ σ1 B Bc inside Ψ cΨ
  have one : ∀ z ∈ F, most B {z} (ask K R M₀) Ψ = heft K R M₀ Ψ z / mass K R M₀ := fun z hz => by
    rw [most_one Bc e cΨ hz, said_begun, heft]
  have all := most_add Bc e s0 hσ σ1 cΨ
  have sum : ∑ z ∈ F, ‖said (ask K R M₀ z) Ψ‖ ^ 2 / mass K R M₀ = ∑ z ∈ F, most B {z} (ask K R M₀) Ψ := Finset.sum_congr rfl fun z hz => (most_one Bc e cΨ hz).symm
  rw [sum] at all
  refine ⟨close ?_ ε0 le_rfl all.1 all.2, one, fun z hz z' hz' ne x => ((gone z hz x).2 z' hz' ne).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  · refine Finset.sum_nonneg fun z hz => ?_
    rw [one z hz]
    exact div_nonneg (sq_nonneg _) (mass_pos K R0 M₀).le
  · have b : ε / (1 + ε) ≤ ε := div_le_self ε0.le (by linarith only [ε0])
    exact (le_mul_of_one_le_left s0 (le_add_of_nonneg_left (Nat.cast_nonneg N))).trans (big.trans b)

/-! ### Histories at later moments -/

omit [Fintype ι] [DecidableEq ι] in
/-- Finitely many positive numbers have a positive lower bound. -/
theorem lowest (F : Finset α) {f : α → ℝ} (h : ∀ j ∈ F, 0 < f j) : ∃ m, 0 < m ∧ ∀ j ∈ F, m ≤ f j := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a F _ ih =>
    obtain ⟨m, m0, hm⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨min m (f a), lt_min m0 (h a (Finset.mem_insert_self a F)), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hm j hj)

/-- Along a history that goes on for a finite time, the widths have bounds, the place and the momentum stay in a ball, and the number in front is not zero. -/
theorem along_one {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} {q p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (y : Motion L T q p) (g : Goes L T q p M c A) (one : c 0 ≠ 0) :
    ∃ μ b r, 0 < μ ∧ 0 ≤ r ∧ ∀ s ∈ Icc 0 T, Width μ b (M s) ∧ ‖(q s, p s)‖ ≤ r ∧ c s ≠ 0 := by
  obtain ⟨μ, μ0, low⟩ := g.held
  obtain ⟨r, hr⟩ := isCompact_Icc.exists_bound_of_continuousOn (y.cont.prodMk y.cont_p)
  have cM : ContinuousOn M (Icc 0 T) := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => fun s hs => (g.width s hs i j).continuousAt.continuousWithinAt
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cM
  have cN : ∀ i j, ContinuousOn (fun s => (starRingEnd ℂ) (M s i j)) (Icc 0 T) := fun i j => Complex.continuous_conj.comp_continuousOn (continuousOn_pi.mp (continuousOn_pi.mp cM i) j)
  have cast : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 T) → ContinuousOn (fun s => (f s : ℂ)) (Icc 0 T) := fun h => Complex.continuous_ofReal.comp_continuousOn h
  have ca : ContinuousOn (fun s => -(1 / 2) * (starRingEnd ℂ) (Anywave.trace L (q s) (fun i => (p s i : ℂ)) fun i j => (starRingEnd ℂ) (M s i j))) (Icc 0 T) := by
    unfold Anywave.trace
    exact continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn (((continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => (cast ((o.metric i j).continuous.comp_continuousOn y.cont)).mul (cN i j)).add
      (continuousOn_finset_sum _ fun i _ => (cast ((o.first i).continuous.comp_continuousOn y.cont)).mul (cast (continuousOn_pi.mp y.cont_p i)))).add (continuousOn_const.mul (cast (o.fade.continuous.comp_continuousOn y.cont)))))
  refine ⟨μ, b, max r 0, μ0, le_max_right _ _, fun s hs => ⟨⟨g.even s, low s hs, fun i j => ?_⟩, (hr s hs).trans (le_max_left _ _), Separatehistories.number_ne ca g.number one hs⟩⟩
  exact ((norm_le_pi_norm (M s i) j).trans (norm_le_pi_norm (M s) i)).trans (hb s hs)

/-- The bounds for finitely many histories together. -/
theorem along_all {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} {F : Finset α} {q p : α → ℝ → ι → ℝ} {M : α → ℝ → ι → ι → ℂ} {c : α → ℝ → ℂ} {A : α → ℝ → ℝ} (y : ∀ j ∈ F, Motion L T (q j) (p j)) (g : ∀ j ∈ F, Goes L T (q j) (p j) (M j) (c j) (A j)) (one : ∀ j ∈ F, c j 0 ≠ 0) :
    ∃ μ b r, 0 < μ ∧ ∀ j ∈ F, ∀ s ∈ Icc 0 T, Width μ b (M j s) ∧ ‖(q j s, p j s)‖ ≤ r ∧ c j s ≠ 0 := by
  have h : ∀ j, ∃ μ b r : ℝ, j ∈ F → 0 < μ ∧ 0 ≤ r ∧ ∀ s ∈ Icc 0 T, Width μ b (M j s) ∧ ‖(q j s, p j s)‖ ≤ r ∧ c j s ≠ 0 := fun j => by
    by_cases hj : j ∈ F
    · obtain ⟨μ, b, r, h⟩ := along_one o (y j hj) (g j hj) (one j hj)
      exact ⟨μ, b, r, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hj⟩
  choose μ b r h using h
  obtain ⟨m, m0, hm⟩ := lowest F fun j hj => (h j hj).1
  refine ⟨m, ∑ j ∈ F, |b j|, ∑ j ∈ F, |r j|, m0, fun j hj s hs => ?_⟩
  obtain ⟨w, i, e⟩ := (h j hj).2.2 s hs
  have big : ∀ f : α → ℝ, f j ≤ ∑ j ∈ F, |f j| := fun f => (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) hj)
  exact ⟨⟨w.even, fun x => (mul_le_mul_of_nonneg_right (hm j hj) (far_nonneg x)).trans (w.low x), fun i k => (w.size i k).trans (big b)⟩, i.trans (big r), e⟩

/-- **Different histories in one state exclude each other at every moment.** Take finitely many histories of one law with smooth coefficients, for the time `T`, with different starts, and along each of them its own packet. For all large `K` and at each moment `s` the following holds for every state. The largest part that the answers of all histories together can account for is the sum of the largest parts for each history alone, up to the relative error `ε`. The part for one history alone is the square of what the state says there, divided by the sum of the square of the packet. How large `K` has to be depends on the histories, but neither on the moment nor on the state. -/
theorem histories_add [CompleteSpace W] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} {F : Finset α} {q p : α → ℝ → ι → ℝ} {M : α → ℝ → ι → ι → ℂ} {c : α → ℝ → ℂ} {A : α → ℝ → ℝ} (y : ∀ j ∈ F, Motion L T (q j) (p j)) (g : ∀ j ∈ F, Goes L T (q j) (p j) (M j) (c j) (A j)) (one : ∀ j ∈ F, c j 0 ≠ 0)
    (other : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → (q i 0, p i 0) ≠ (q j 0, p j 0)) (R0 : 0 < R) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ s ∈ Icc 0 T, ∀ B : Set (ι → ℝ), IsCompact B → (∀ j ∈ F, ∀ x, far (x - q j s) ≤ R ^ 2 → x ∈ B) → ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ B →
      |most B F (fun j => packet K R (q j) (p j) (M j) (c j) (A j) s) Ψ - ∑ j ∈ F, most B {j} (fun j => packet K R (q j) (p j) (M j) (c j) (A j) s) Ψ| ≤ ε * ∑ j ∈ F, most B {j} (fun j => packet K R (q j) (p j) (M j) (c j) (A j) s) Ψ ∧
      ∀ j ∈ F, most B {j} (fun j => packet K R (q j) (p j) (M j) (c j) (A j) s) Ψ = ‖told K R (q j) (p j) (M j) (c j) (A j) Ψ s‖ ^ 2 / ∫ x, ‖packet K R (q j) (p j) (M j) (c j) (A j) s x‖ ^ 2 := by
  classical
  obtain ⟨μ, b, r, μ0, bounds⟩ := along_all o y g one
  obtain ⟨l, l0, stay⟩ := Separatehistories.stay_apart o r
  have start : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → 0 < apart (q i 0, p i 0) (q j 0, p j 0) := fun i hi j hj ij => by
    have h := Separatehistories.norm_sq_le (q i 0 - q j 0) (p i 0 - p j 0)
    have : 0 < ‖(q i 0 - q j 0, p i 0 - p j 0)‖ := norm_pos_iff.mpr fun h => other i hi j hj ij (sub_eq_zero.mp h)
    exact lt_of_lt_of_le (by positivity) h
  obtain ⟨m, m0, hm⟩ := lowest ((F ×ˢ F).filter fun z => z.1 ≠ z.2) (f := fun z => apart (q z.1 0, p z.1 0) (q z.2 0, p z.2 0)) fun z hz => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hz
    exact start _ (Finset.mem_product.mp a).1 _ (Finset.mem_product.mp a).2 b
  obtain ⟨d, hd⟩ : ∃ d, d = √(Real.exp (-(l * T)) * m) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; exact Real.sqrt_pos.mpr (mul_pos (Real.exp_pos _) m0)
  obtain ⟨K₀, K1, hK₀⟩ := large (C := rate ι R μ b) d0 (show 0 < ε / (1 + ε) by positivity) F.card
  refine ⟨K₀, K1, fun K hK s hs B Bc inside Ψ cΨ => ?_⟩
  have sep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → d ^ 2 ≤ apart (q i s, p i s) (q j s, p j s) := fun i hi j hj ij => by
    have h := stay T _ _ _ _ (y i hi) (y j hj) (fun s hs => ⟨(bounds i hi s hs).2.1, (bounds j hj s hs).2.1⟩) s hs
    refine le_trans ?_ h
    rw [hd, Real.sq_sqrt (by positivity)]
    refine mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hs.2 l0))) ?_ m0.le (Real.exp_pos _).le
    exact hm (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, ij⟩)
  have e := exclude (K1.trans hK) R0 μ0 d0 (F := F) (g := fun j => packet K R (q j) (p j) (M j) (c j) (A j) s) (u := fun j => (starRingEnd ℂ) (c j s) * Complex.exp (((-(K * A j s) : ℝ) : ℂ) * Complex.I)) (M := fun j => M j s) (z := fun j => (q j s, p j s)) (b := b)
    (fun j _ x => packet_look K R (q j) (p j) (M j) (c j) (A j) s x) (fun j hj => norm_pos_iff.mp (by rw [number_size]; exact norm_pos_iff.mpr (bounds j hj s hs).2.2)) (fun j hj => (bounds j hj s hs).1) sep inside
  have s0 : 0 ≤ rate ι R μ b / (√K * d) := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have σ1 : ε / (1 + ε) < 1 := by rw [div_lt_one (by positivity)]; linarith only [ε0]
  have hσ : ((F.card : ℝ) - 1) * (rate ι R μ b / (√K * d)) ≤ ε / (1 + ε) := (mul_le_mul_of_nonneg_right (by linarith) s0).trans (hK₀ K hK)
  have all := most_add Bc e s0 hσ σ1 cΨ
  rw [← Finset.sum_congr rfl fun j hj => most_one Bc e cΨ hj] at all
  refine ⟨close (Finset.sum_nonneg fun j hj => ?_) ε0 le_rfl all.1 all.2, fun j hj => ?_⟩
  · rw [most_one Bc e cΨ hj]
    exact div_nonneg (sq_nonneg _) (e.pos j hj).le
  · rw [most_one Bc e cΨ hj, ← e.full j hj]
    rfl
end

#print axioms packet_look
#print axioms number_size
#print axioms ask_look
#print axioms ask_mass
#print axioms exclude
#print axioms width_of
#print axioms said_begun
#print axioms overlap
#print axioms starts_add
#print axioms close
#print axioms large
#print axioms starts_limit
#print axioms lowest
#print axioms along_one
#print axioms along_all
#print axioms histories_add
end Separately
