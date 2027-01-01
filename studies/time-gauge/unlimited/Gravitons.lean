import Limitless
import Oscillator
import Amplitude

/- **Real gravitational waves without a limit on their energy.** Each wave is a field f and a momentum g with f g - g f = i. It can hold any number of quanta. New waves come in for ever, at a fixed
   shortest wavelength. The matter can be anything whose energy is bounded below. This file proves that such a universe meets all assumptions of the main theorem. -/
namespace Gravitons
open Complex Set Fields Hush Canonical Oscillator Amplitude Realm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The waves and the matter. Wave i comes in at the size S i, with the strengths α i of its kinetic energy and β i of its potential energy. x i and y i describe its quiet state, and p σ i is the question
    whether it is in this state, for the two parts σ of the state of the universe. -/
structure Waves (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  k : ℝ
  e : ℝ
  ν : ℝ
  h : ℝ
  H : Op E
  S : ℕ → ℝ
  f : ℕ → Op E
  g : ℕ → Op E
  α : ℕ → ℝ
  β : ℕ → ℝ
  x : ℕ → ℝ → ℂ
  y : ℕ → ℝ → ℂ
  p : Bool → ℕ → ℝ → Op E
  V : ℕ → Submodule ℂ (ℝ → E)

namespace Waves
variable (G : Waves E)

/-- The bound for the mean energy of wave i in its quiet state. -/
noncomputable def μ (i : ℕ) (s : ℝ) : ℝ := G.e * G.S i ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)
noncomputable def K (i : ℕ) (s : ℝ) : Op E := net (al (G.α i) s) (be (G.β i) s) (mean (G.α i) (G.β i) (G.x i) (G.y i) s) (G.f i) (G.g i)
noncomputable def K' (i : ℕ) (s : ℝ) : Op E := net (-(4 / s) * al (G.α i) s) (-(4 / 3 / s) * be (G.β i) s) (mean' (G.α i) (G.β i) (G.x i) (G.y i) s) (G.f i) (G.g i)
noncomputable def W (i : ℕ) (s : ℝ) : Op E := Canonical.W (al (G.α i) s) (be (G.β i) s) (2 * G.μ i s) (G.f i) (G.g i)
noncomputable def W' (i : ℕ) (s : ℝ) : Op E := ((-(4 / 3 / s) : ℝ) : ℂ) • G.W i s + ((-(8 / 3 / s) : ℝ) : ℂ) • P (al (G.α i) s) (G.g i)
/-- In the other part of the state the waves move backwards. -/
def fst (σ : Bool) (i : ℕ) (s : ℝ) : ℂ := if σ then G.x i s else (starRingEnd ℂ) (G.x i s)
def snd (σ : Bool) (i : ℕ) (s : ℝ) : ℂ := if σ then G.y i s else -(starRingEnd ℂ) (G.y i s)

/-- The universe of these waves, as the main theorem sees it. -/
noncomputable def world : World E where
  k := G.k
  r := 8
  ν := G.ν
  e := 6 * G.e
  c := 1
  h := G.h
  H := G.H
  S := G.S
  K := G.K
  K' := G.K'
  W := G.W
  W' := G.W'
  p := G.p
  V := G.V

/-- **What is assumed about the waves.** They obey the rule f g - g f = i of quantum theory, their quiet states move by Schrödinger's equation (mode, mp), they do not act on each other or on the matter directly, their mean
    energy is at most e/S² when they come in, and at most ν s² of them have come in up to the size s. The last lines say that the regular curves of states can be multiplied by smooth functions and by the operators. -/
structure Holds : Prop where
  k0 : 0 < G.k
  ν0 : 0 < G.ν
  e0 : 0 < G.e
  h0 : 0 ≤ G.h
  mono : Monotone G.S
  room : ∀ i : ℕ, (i : ℝ) + 1 ≤ G.ν * G.S i ^ 2
  pair : ∀ i, Pair (G.f i) (G.g i)
  mode : ∀ i, Mode G.k (G.S i) (G.α i) (G.β i) (G.x i) (G.y i)
  start : ∀ i, mean (G.α i) (G.β i) (G.x i) (G.y i) (G.S i) ≤ G.e / G.S i ^ 2
  symH : G.H.IsSymmetric
  lowH : ∀ u, -(G.h * ‖u‖ ^ 2) ≤ (inner ℂ u (G.H u)).re
  asks : ∀ σ i s, G.S i ≤ s → Asks (G.p σ i s)
  quiet : ∀ σ i s, G.S i ≤ s → lower (G.fst σ i s) (G.snd σ i s) (G.f i) (G.g i) * G.p σ i s = 0
  same : ∀ i, G.p false i (G.S i) = G.p true i (G.S i)
  ff : ∀ i j, i ≠ j → Commute (G.f i) (G.f j)
  fg : ∀ i j, i ≠ j → Commute (G.f i) (G.g j)
  gg : ∀ i j, i ≠ j → Commute (G.g i) (G.g j)
  fp : ∀ σ i j, i ≠ j → ∀ s, G.S j ≤ s → Commute (G.f i) (G.p σ j s)
  gp : ∀ σ i j, i ≠ j → ∀ s, G.S j ≤ s → Commute (G.g i) (G.p σ j s)
  pp : ∀ σ τ i j, i ≠ j → ∀ s t, G.S i ≤ s → G.S j ≤ t → Commute (G.p σ i s) (G.p τ j t)
  Hf : ∀ i, Commute G.H (G.f i)
  Hg : ∀ i, Commute G.H (G.g i)
  Hp : ∀ σ i s, G.S i ≤ s → Commute G.H (G.p σ i s)
  calm : 72 * G.e * G.ν + 2 * (G.h / (G.k * G.S 0) ^ 2) ≤ 1 / 12
  smooth : ∀ n, ∀ φ φ' : ℝ → ℝ, (∀ s ∈ Icc (G.S n) (G.S (n + 1)), HasDerivWithinAt φ (φ' s) (Icc (G.S n) (G.S (n + 1))) s) → ∀ v ∈ G.V n, (fun s => (φ s : ℂ) • v s) ∈ G.V n
  mf : ∀ n i, i ≤ n → Moves (G.V n) (Icc (G.S n) (G.S (n + 1))) (fun _ => G.f i) (fun _ => 0)
  mg : ∀ n i, i ≤ n → Moves (G.V n) (Icc (G.S n) (G.S (n + 1))) (fun _ => G.g i) (fun _ => 0)
  mH : ∀ n, Moves (G.V n) (Icc (G.S n) (G.S (n + 1))) (fun _ => G.H) (fun _ => 0)
  md : ∀ n i, n < i → Moves (G.V n) (Icc (G.S n) (G.S (n + 1))) (fun _ => G.p true i (G.S i)) (fun _ => 0)
  mp : ∀ σ n i, i ≤ n → Moves (G.V n) (Icc (G.S n) (G.S (n + 1))) (G.p σ i) (fun s => (-(World.sg σ) * I * (G.k * s / 2 : ℝ) : ℂ) • (G.K i s * G.p σ i s - G.p σ i s * G.K i s))

variable {G}

section
variable (H : G.Holds)
include H
namespace Holds

theorem Sp (i : ℕ) : 0 < G.S i := (H.mode i).S0

theorem pos {i : ℕ} {s : ℝ} (hs : G.S i ≤ s) : 0 < s := (H.Sp i).trans_le hs

theorem μ0 {i : ℕ} {s : ℝ} (hs : G.S i ≤ s) : 0 < G.μ i s := by
  have := H.pos hs; have := H.Sp i; have := H.e0
  unfold Waves.μ; positivity

/-- The mean energy stays below the bound. -/
theorem mean_le {i : ℕ} {s : ℝ} (hs : G.S i ≤ s) : mean (G.α i) (G.β i) (G.x i) (G.y i) s ≤ G.μ i s := by
  have p := H.pos hs; have q := H.Sp i
  refine (falls (H.mode i) hs).trans ?_
  have e : G.S i ^ (4 / 3 : ℝ) * (1 / G.S i ^ 2) = G.S i ^ (-(2 / 3) : ℝ) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg q.le, ← Real.rpow_add q]; norm_num
  unfold Waves.μ
  calc _ ≤ G.S i ^ (4 / 3 : ℝ) * (G.e / G.S i ^ 2) * s ^ (-(4 / 3) : ℝ) := by gcongr; exact H.start i
    _ = _ := by rw [← e]; ring

theorem signs {i : ℕ} {s : ℝ} (hs : G.S i ≤ s) : 0 ≤ al (G.α i) s ∧ 0 ≤ be (G.β i) s ∧ al (G.α i) s * be (G.β i) s ≤ G.μ i s ^ 2 := by
  obtain ⟨a, b, c, -⟩ := mean0 (H.mode i).α0 (H.mode i).β0 (x := G.x i) (y := G.y i) (H.pos hs)
  refine ⟨a, b, (weak a b (conserved (H.mode i) hs)).trans ?_⟩
  exact pow_le_pow_left₀ c (H.mean_le hs) 2

theorem ground (σ : Bool) {i : ℕ} {s : ℝ} (hs : G.S i ≤ s) : Ground (G.fst σ i s) (G.snd σ i s) (G.f i) (G.g i) (G.p σ i s) := by
  refine ⟨H.pair i, ?_, H.asks σ i s hs, H.quiet σ i s hs⟩
  have := conserved (H.mode i) hs
  cases σ
  · simp only [fst, snd, Bool.false_eq_true, if_false, map_neg, RCLike.conj_conj]
    linear_combination this
  · simpa only [fst, snd, if_true] using this

omit H in
theorem sizes (σ : Bool) (i : ℕ) (s : ℝ) : normSq (G.fst σ i s) = normSq (G.x i s) ∧ normSq (G.snd σ i s) = normSq (G.y i s) := by
  cases σ <;> simp [fst, snd]

theorem hush (σ : Bool) {i : ℕ} {s : ℝ} (hs : G.S i ≤ s) : Quiet (G.K i s) (G.K' i s) (G.W i s) (G.p σ i s) (6 * G.μ i s) (8 / s) := by
  have p := H.pos hs
  obtain ⟨a, b, -⟩ := H.signs hs
  obtain ⟨-, -, -, -, m1, -⟩ := mean0 (H.mode i).α0 (H.mode i).β0 (x := G.x i) (y := G.y i) p
  obtain ⟨n1, n2⟩ := sizes (G := G) σ i s
  have t : 0 < 4 / s := by positivity
  have t' : 0 < 4 / 3 / s := by positivity
  have e : -(4 / s) * al (G.α i) s * normSq (G.fst σ i s) + -(4 / 3 / s) * be (G.β i) s * normSq (G.snd σ i s) = mean' (G.α i) (G.β i) (G.x i) (G.y i) s := by rw [n1, n2]; unfold mean'; ring
  have e' : al (G.α i) s * normSq (G.fst σ i s) + be (G.β i) s * normSq (G.snd σ i s) = mean (G.α i) (G.β i) (G.x i) (G.y i) s := by rw [n1, n2]; rfl
  have := (H.ground σ hs).quiet (μ := G.μ i s) (δ := 8 / s) (α' := -(4 / s) * al (G.α i) s) (β' := -(4 / 3 / s) * be (G.β i) s) a b (by nlinarith) (by nlinarith) (by positivity) (by rw [e']; exact H.mean_le hs)
    (by rw [e]; calc _ ≤ _ := m1
                  _ ≤ 4 / s * G.μ i s := by gcongr; exact H.mean_le hs
                  _ = _ := by ring)
  rw [e, e'] at this
  exact this

/-- The means of the three energies of one wave. -/
theorem lows {i : ℕ} {s : ℝ} (hs : G.S i ≤ s) (u : E) : -(G.μ i s * ‖u‖ ^ 2) ≤ (inner ℂ u (G.K i s u)).re ∧ (inner ℂ u (G.K' i s u)).re ≤ 4 / s * G.μ i s * ‖u‖ ^ 2 := by
  have p := H.pos hs
  obtain ⟨a, b, -⟩ := H.signs hs
  obtain ⟨-, -, m0, m00, m1, -⟩ := mean0 (H.mode i).α0 (H.mode i).β0 (x := G.x i) (y := G.y i) p
  obtain ⟨n1, n2⟩ := nonneg (H.pair i) a b u
  have ml := H.mean_le hs
  have nn : ∀ m : ℝ, (inner ℂ u ((m : ℂ) • u)).re = m * ‖u‖ ^ 2 := fun m => by rw [inner_smul_right, re_ofReal_mul, inner_self_eq_norm_sq_to_K]; norm_cast
  have u0 := sq_nonneg ‖u‖
  constructor
  · unfold Waves.K net
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, inner_sub_right, inner_add_right, sub_re, add_re, nn]
    nlinarith [mul_le_mul_of_nonneg_right ml u0]
  · have e : G.K' i s u = ((-(4 / s) : ℝ) : ℂ) • P (al (G.α i) s) (G.g i) u + ((-(4 / 3 / s) : ℝ) : ℂ) • P (be (G.β i) s) (G.f i) u - (mean' (G.α i) (G.β i) (G.x i) (G.y i) s : ℂ) • u := by
      unfold Waves.K' net P
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, smul_smul, ofReal_mul]
    rw [e, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, sub_re, add_re, re_ofReal_mul, re_ofReal_mul, nn]
    have h1 : 0 ≤ 4 / s * (inner ℂ u (P (al (G.α i) s) (G.g i) u)).re := by positivity
    have h2 : 0 ≤ 4 / 3 / s * (inner ℂ u (P (be (G.β i) s) (G.f i) u)).re := by positivity
    have h3 : -mean' (G.α i) (G.β i) (G.x i) (G.y i) s * ‖u‖ ^ 2 ≤ 4 / s * G.μ i s * ‖u‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right (m1.trans ?_) u0; gcongr
    linarith

/-- The energy W is larger than the energy K and its rate of change on every state. -/
theorem larger {i : ℕ} {s : ℝ} (hs : G.S i ≤ s) (u : E) : ‖G.K i s u‖ ≤ ‖G.W i s u‖ ∧ ‖G.K' i s u‖ ≤ 8 / s * ‖G.W i s u‖ := by
  have p := H.pos hs
  obtain ⟨a, b, ab⟩ := H.signs hs
  obtain ⟨-, -, m0, m00, m1, -⟩ := mean0 (H.mode i).α0 (H.mode i).β0 (x := G.x i) (y := G.y i) p
  have ml := H.mean_le hs
  have μ0 := (H.μ0 hs).le
  have u0 := sq_nonneg ‖u‖
  constructor
  · set c := mean (G.α i) (G.β i) (G.x i) (G.y i) s + 2 * G.μ i s with hc
    have c0 : 0 ≤ c := by positivity
    have e : G.W i s u = G.K i s u + (c : ℂ) • u := by
      unfold Waves.K Waves.W net Canonical.W
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, hc, ofReal_add, ofReal_mul]; module
    have l := (H.lows hs u).1
    have k : ‖G.W i s u‖ ^ 2 = ‖G.K i s u‖ ^ 2 + 2 * (c * (inner ℂ u (G.K i s u)).re) + (c * ‖u‖) ^ 2 := by
      rw [e, @norm_add_sq ℂ, inner_smul_right, norm_smul, norm_real, Real.norm_of_nonneg c0]
      change _ + 2 * ((c : ℂ) * _).re + _ = _
      rw [re_ofReal_mul, show (inner ℂ (G.K i s u) u).re = (inner ℂ u (G.K i s u)).re from inner_re_symm (𝕜 := ℂ) _ _]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    have h1 := mul_le_mul_of_nonneg_left l c0
    have h2 : 0 ≤ c * mean (G.α i) (G.β i) (G.x i) (G.y i) s * ‖u‖ ^ 2 := by positivity
    rw [k, mul_pow]
    have h3 : c ^ 2 * ‖u‖ ^ 2 = c * mean (G.α i) (G.β i) (G.x i) (G.y i) s * ‖u‖ ^ 2 + 2 * (c * (G.μ i s * ‖u‖ ^ 2)) := by rw [hc]; ring
    linarith
  · obtain ⟨q1, q2, q3⟩ := parts (H.pair i) a b (w := 2 * G.μ i s) (by positivity) (by nlinarith) u
    change _ ≤ ‖G.W i s u‖ at q1 q2 q3
    have e : G.K' i s u = ((-(4 / s) : ℝ) : ℂ) • P (al (G.α i) s) (G.g i) u + ((-(4 / 3 / s) : ℝ) : ℂ) • P (be (G.β i) s) (G.f i) u - (mean' (G.α i) (G.β i) (G.x i) (G.y i) s : ℂ) • u := by
      unfold Waves.K' net P
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, smul_smul, ofReal_mul]
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, norm_smul, norm_real, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg, abs_of_pos (by positivity : 0 < 4 / s), abs_of_pos (by positivity : 0 < 4 / 3 / s), abs_of_nonpos (by linarith : mean' (G.α i) (G.β i) (G.x i) (G.y i) s ≤ 0)]
    calc _ ≤ 4 / s * ‖G.W i s u‖ + 4 / 3 / s * ‖G.W i s u‖ + 4 / s * G.μ i s * ‖u‖ := by gcongr; exact m1.trans (by gcongr)
      _ = 4 / s * ‖G.W i s u‖ + 4 / 3 / s * ‖G.W i s u‖ + 2 / s * (2 * G.μ i s * ‖u‖) := by ring
      _ ≤ 4 / s * ‖G.W i s u‖ + 4 / 3 / s * ‖G.W i s u‖ + 2 / s * ‖G.W i s u‖ := by gcongr
      _ = 22 / 3 * (1 / s * ‖G.W i s u‖) := by ring
      _ ≤ 8 * (1 / s * ‖G.W i s u‖) := by gcongr; norm_num
      _ = _ := by ring

theorem sums {n : ℕ} {s : ℝ} (hs : G.S n ≤ s) : ∑ i ∈ Finset.range (n + 1), G.μ i s ≤ 3 / 2 * G.e * G.ν := by
  have p := H.pos hs; have e0 := H.e0; have q := H.Sp n; have ν0 := H.ν0
  have c : ((n + 1 : ℕ) : ℝ) ≤ G.ν * s ^ 2 := by
    push_cast
    calc _ ≤ _ := H.room n
      _ ≤ _ := by gcongr
  have E := Wavelength.entries (q := 2 / 3) H.ν0 H.Sp H.room p c (by norm_num) (by norm_num)
  have e1 : s ^ (-(4 / 3) : ℝ) * s ^ (2 * (2 / 3) : ℝ) = 1 := by rw [rj p (c := 0) (by norm_num), Real.rpow_zero]
  calc _ = G.e * s ^ (-(4 / 3) : ℝ) * ∑ j ∈ Finset.range (n + 1), G.S j ^ (2 * (2 / 3 - 1) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [show (2 * (2 / 3 - 1) : ℝ) = -(2 / 3) by norm_num]; unfold Waves.μ; ring
    _ ≤ G.e * s ^ (-(4 / 3) : ℝ) * (G.ν / (2 / 3) * s ^ (2 * (2 / 3) : ℝ)) := mul_le_mul_of_nonneg_left E (by positivity)
    _ = 3 / 2 * G.e * G.ν * (s ^ (-(4 / 3) : ℝ) * s ^ (2 * (2 / 3) : ℝ)) := by ring
    _ = _ := by rw [e1, mul_one]

omit H in
theorem symP {a : ℝ} {g : Op E} (h : g.IsSymmetric) : (P a g).IsSymmetric := fun u v => by
  simp only [P, LinearMap.smul_apply, Module.End.mul_apply, inner_smul_left, inner_smul_right, conj_ofReal]; rw [h, h]

omit H in
theorem symNet {a b m : ℝ} {f g : Op E} (h : Pair f g) : (net a b m f g).IsSymmetric := fun u v => by
  simp only [net, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal]
  rw [symP h.symg, symP h.symf]

omit H in
theorem comP {O g : Op E} {a : ℝ} (h : Commute O g) : Commute O (P a g) := (h.mul_right h).smul_right _

omit H in
theorem comNet {O f g : Op E} {a b m : ℝ} (hf : Commute O f) (hg : Commute O g) : Commute O (net a b m f g) := ((comP hg).add_right (comP hf)).sub_right ((Commute.one_right O).smul_right _)

omit H in
theorem comW {O f g : Op E} {a b w : ℝ} (hf : Commute O f) (hg : Commute O g) : Commute O (Canonical.W a b w f g) := ((comP hg).add_right (comP hf)).add_right ((Commute.one_right O).smul_right _)

/-- **The rest of the universe** is an energy that is not negative and does not see wave i. -/
theorem rest {n i : ℕ} (l : i ≤ n) {s : ℝ} (hs : s ∈ G.world.D n) : Rest (G.f i) (G.g i) (1 + G.world.T n s - G.W i s) := by
  have hn : G.S n ≤ s := hs.1
  have hi : G.S i ≤ s := (H.mono l).trans hn
  have g : ∀ j ∈ Finset.range (n + 1), G.S j ≤ s := fun j hj => (H.mono (by have := Finset.mem_range.mp hj; omega)).trans hn
  have m : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have e : 1 + G.world.T n s - G.W i s = 1 + (∑ j ∈ (Finset.range (n + 1)).erase i, G.K j s + (G.world.b s : ℂ) • G.H) - ((mean (G.α i) (G.β i) (G.x i) (G.y i) s + 2 * G.μ i s : ℝ) : ℂ) • 1 := by
    have k : G.K i s - G.W i s = -(((mean (G.α i) (G.β i) (G.x i) (G.y i) s + 2 * G.μ i s : ℝ) : ℂ) • 1) := by unfold Waves.K Waves.W net Canonical.W; push_cast; module
    have r := (Realm.rest (U := G.world) l s).1
    change G.world.T n s - G.K i s = ∑ j ∈ (Finset.range (n + 1)).erase i, G.K j s + (G.world.b s : ℂ) • G.H at r
    calc _ = 1 + (G.world.T n s - G.K i s) + (G.K i s - G.W i s) := by abel
      _ = _ := by rw [r, k]; abel
  have ce : ∀ O : Op E, (∀ j ∈ Finset.range (n + 1), j ≠ i → Commute (G.K j s) O) → Commute G.H O → Commute (1 + G.world.T n s - G.W i s) O := fun O h1 h2 => by
    rw [e]
    exact ((Commute.one_left O).add_left ((Commute.sum_left _ _ _ fun j hj => h1 j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)).add_left (h2.smul_left _))).sub_left ((Commute.one_left O).smul_left _)
  refine ⟨?_, ce _ (fun j _ ne => (comNet (H.ff i j ne.symm) (H.fg i j ne.symm)).symm) (H.Hf i), ce _ (fun j _ ne => (comNet (H.fg j i ne).symm (H.gg i j ne.symm)).symm) (H.Hg i), fun u => ?_⟩
  · intro u v
    rw [e]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.one_apply, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_ofReal, H.symH u v]
    congr 3
    exact Finset.sum_congr rfl fun j _ => symNet (H.pair j) u v
  · have nn : ∀ m : ℝ, (inner ℂ u ((m : ℂ) • u)).re = m * ‖u‖ ^ 2 := fun m => by rw [inner_smul_right, re_ofReal_mul, inner_self_eq_norm_sq_to_K]; norm_cast
    have n1 : (inner ℂ u u).re = ‖u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have u0 := sq_nonneg ‖u‖
    have k0 := H.k0; have S0 := H.Sp 0; have h0 := H.h0; have s0 : G.S 0 ≤ s := (H.mono (Nat.zero_le n)).trans hn
    have p := S0.trans_le s0
    have b0 : 0 ≤ G.world.b s := by unfold World.b; positivity
    have b1 : G.world.b s * G.h ≤ G.h / (G.k * G.S 0) ^ 2 := by
      change 1 / (G.k * s) ^ 2 * G.h ≤ _
      rw [one_div_mul_eq_div]; gcongr
    have t1 : -((∑ j ∈ (Finset.range (n + 1)).erase i, G.μ j s) * ‖u‖ ^ 2) ≤ ∑ j ∈ (Finset.range (n + 1)).erase i, (inner ℂ u (G.K j s u)).re := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j hj => (H.lows (g j (Finset.mem_of_mem_erase hj)) u).1
    have t2 := mul_le_mul_of_nonneg_left (H.lowH u) b0
    have t3 := Finset.add_sum_erase _ (fun j => G.μ j s) m
    have t4 := H.sums hn
    have t5 : 0 ≤ ∑ j ∈ (Finset.range (n + 1)).erase i, G.μ j s := Finset.sum_nonneg fun j hj => (H.μ0 (g j (Finset.mem_of_mem_erase hj))).le
    have ml := H.mean_le hi
    have c := H.calm
    have eν := mul_nonneg H.e0.le H.ν0.le
    have hq : 0 ≤ G.h / (G.k * G.S 0) ^ 2 := by positivity
    rw [e]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, Module.End.one_apply, inner_sub_right, inner_add_right, inner_sum, sub_re, add_re, re_sum]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, nn, n1, inner_smul_right, re_ofReal_mul]
    have fin : 0 ≤ (1 - ∑ j ∈ (Finset.range (n + 1)).erase i, G.μ j s - G.world.b s * G.h - (mean (G.α i) (G.β i) (G.x i) (G.y i) s + 2 * G.μ i s)) * ‖u‖ ^ 2 := by
      refine mul_nonneg ?_ u0; simp only at t3; nlinarith
    nlinarith

#print axioms hush
#print axioms larger
#print axioms rest
end Holds
end
end Waves
end Gravitons
