import Gravitons

/- **Time lasts for ever with real gravitational waves without a limit on their energy.** The waves of the file Gravitons meet all assumptions of the main theorem. -/
namespace Relic
open Complex Set Fields Hush Canonical Oscillator Amplitude Realm Gravitons Gravitons.Waves Gravitons.Waves.Holds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : Waves E}

/-- A constant operator times a number that depends on the size. -/
theorem scale {V : Submodule ℂ (ℝ → E)} {D : Set ℝ} {O : Op E} {φ φ' : ℝ → ℝ} (cl : ∀ v ∈ V, (fun s => (φ s : ℂ) • v s) ∈ V) (d : ∀ s ∈ D, HasDerivWithinAt φ (φ' s) D s) (h : Moves V D (fun _ => O) (fun _ => 0)) :
    Moves V D (fun s => (φ s : ℂ) • O) (fun s => (φ' s : ℂ) • O) := fun v hv v' dv => by
  obtain ⟨h1, h2⟩ := h v hv v' dv
  refine ⟨cl _ h1, fun s hs => ((ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s (d s hs)).smul (h2 s hs)).congr_deriv ?_⟩
  simp only [LinearMap.zero_apply, zero_add, LinearMap.smul_apply, ofRealCLM_apply, Function.comp_apply]; abel

theorem μ_rate (i : ℕ) {s : ℝ} (hs : 0 < s) : HasDerivAt (G.μ i) (-(4 / 3 / s) * G.μ i s) s :=
  (rate (G.e * G.S i ^ (-(2 / 3) : ℝ)) (-(4 / 3)) hs).congr_deriv (by unfold Waves.μ; ring)

theorem close_up {s μ X Y Z ab : ℝ} (p : 0 < s) (μ0 : 0 < μ) (X0 : 0 ≤ X) (l : ab ≤ μ ^ 2) (T : -Y ≤ 4 * ab / (2 * μ) * X) : -(4 / 3 / s) * Z + -(8 / 3 / s) * Y ≤ -(4 / 3 / s) * Z + 1 / s * (6 * μ) * X := by
  have h1 : 4 * ab / (2 * μ) ≤ 2 * μ := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : 8 / 3 / s * -Y ≤ 8 / 3 / s * (2 * μ * X) := by gcongr; exact T.trans (by gcongr)
  have h3 : 0 ≤ 1 / s * μ * X := by positivity
  have e : 8 / 3 / s * (2 * μ * X) = 16 / 3 * (1 / s * μ * X) := by ring
  have e' : 1 / s * (6 * μ) * X = 6 * (1 / s * μ * X) := by ring
  rw [e'] ; rw [e] at h2; linarith

section
variable (H : G.Holds)
include H

theorem kinetic {n i : ℕ} (l : i ≤ n) : Moves (G.V n) (Icc (G.S n) (G.S (n + 1))) (fun s => P (al (G.α i) s) (G.g i)) (fun s => P (-(4 / s) * al (G.α i) s) (G.g i)) := by
  have d : ∀ s ∈ Icc (G.S n) (G.S (n + 1)), HasDerivWithinAt (al (G.α i)) (-(4 / s) * al (G.α i) s) (Icc (G.S n) (G.S (n + 1))) s := fun s hs => (al_rate _ (H.pos hs.1)).hasDerivWithinAt
  exact scale (H.smooth n _ _ d) d (((H.mg n i l).mul (H.mg n i l)).congr fun s _ => by simp)

theorem potential {n i : ℕ} (l : i ≤ n) : Moves (G.V n) (Icc (G.S n) (G.S (n + 1))) (fun s => P (be (G.β i) s) (G.f i)) (fun s => P (-(4 / 3 / s) * be (G.β i) s) (G.f i)) := by
  have d : ∀ s ∈ Icc (G.S n) (G.S (n + 1)), HasDerivWithinAt (be (G.β i)) (-(4 / 3 / s) * be (G.β i) s) (Icc (G.S n) (G.S (n + 1))) s := fun s hs => (be_rate _ (H.pos hs.1)).hasDerivWithinAt
  exact scale (H.smooth n _ _ d) d (((H.mf n i l).mul (H.mf n i l)).congr fun s _ => by simp)

theorem number {n : ℕ} {φ φ' : ℝ → ℝ} (d : ∀ s, G.S n ≤ s → HasDerivAt φ (φ' s) s) : Moves (G.V n) (Icc (G.S n) (G.S (n + 1))) (fun s => (φ s : ℂ) • (1 : Op E)) (fun s => (φ' s : ℂ) • 1) := by
  have d' : ∀ s ∈ Icc (G.S n) (G.S (n + 1)), HasDerivWithinAt φ (φ' s) (Icc (G.S n) (G.S (n + 1))) s := fun s hs => (d s hs.1).hasDerivWithinAt
  exact scale (H.smooth n _ _ d') d' Moves.one

/-- The energy of a wave has a part that falls like s^(-4) and a part that falls like s^(-4/3). -/
theorem fall {i : ℕ} (s : ℝ) (u : E) : G.W' i s u = ((-(4 / 3 / s) : ℝ) : ℂ) • G.W i s u + ((-(8 / 3 / s) : ℝ) : ℂ) • P (al (G.α i) s) (G.g i) u := by
  have := H.k0
  rfl

/-- **All assumptions of the main theorem hold for real gravitational waves.** -/
theorem holds : G.world.Holds := by
  have ε_is : ∀ i s, G.world.ε i s = 6 * G.μ i s := fun i s => by unfold World.ε Waves.μ; change 6 * G.e * G.S i ^ _ * s ^ _ = _; ring
  have S0 := H.Sp 0; have k0 := H.k0; have h0 := H.h0
  have q0 : 0 ≤ G.h / (G.k * G.S 0) ^ 2 := by positivity
  have eν := mul_nonneg H.e0.le H.ν0.le
  have c := H.calm
  have on : ∀ {n i : ℕ}, i ≤ n → ∀ {s : ℝ}, s ∈ G.world.D n → G.S i ≤ s := fun l _ hs => (H.mono l).trans hs.1
  exact {
    k0 := k0
    r0 := by change (0 : ℝ) ≤ 8; norm_num
    ν0 := H.ν0
    e0 := by have := H.e0.le; change 0 ≤ 6 * G.e; positivity
    c0 := zero_le_one
    h0 := h0
    S0 := S0
    mono := H.mono
    room := H.room
    symK := fun i _ _ => symNet (H.pair i)
    symK' := fun i _ _ => symNet (H.pair i)
    symH := H.symH
    quiet := fun σ i s hs => by rw [ε_is]; exact H.hush σ hs
    same := H.same
    own := fun i s hs => by
      have e : G.W i s = G.K i s + ((mean (G.α i) (G.β i) (G.x i) (G.y i) s + 2 * G.μ i s : ℝ) : ℂ) • 1 := by unfold Waves.K Waves.W net Canonical.W; push_cast; module
      change Commute (G.K i s) (G.W i s)
      rw [e]; exact (Commute.refl _).add_right ((Commute.one_right _).smul_right _)
    more := fun _ _ hs u => (H.larger hs u).1
    more' := fun _ _ hs u => (H.larger hs u).2
    low := fun i s hs u => by rw [ε_is]; have := (H.lows hs u).1; have := mul_nonneg (H.μ0 hs).le (sq_nonneg ‖u‖); change _ ≤ (inner ℂ u (G.K i s u)).re; linarith
    thin := fun i s hs u => by
      have p := H.pos hs
      have := (H.lows hs u).2
      have := H.μ0 hs
      have : 0 ≤ 1 / s * G.μ i s * ‖u‖ ^ 2 := by positivity
      rw [ε_is]
      change (inner ℂ u (G.K' i s u)).re ≤ 8 / s * (6 * G.μ i s) * ‖u‖ ^ 2
      have e1 : 8 / s * (6 * G.μ i s) * ‖u‖ ^ 2 = 48 * (1 / s * G.μ i s * ‖u‖ ^ 2) := by ring
      have e2 : 4 / s * G.μ i s * ‖u‖ ^ 2 = 4 * (1 / s * G.μ i s * ‖u‖ ^ 2) := by ring
      linarith
    lowH := H.lowH
    KK := fun i j ne s t _ _ => comNet ((comNet (H.ff j i ne.symm) (H.fg j i ne.symm)).symm) ((comNet (H.fg i j ne).symm (H.gg j i ne.symm)).symm)
    KW := fun i j ne s t _ _ => comW ((comNet (H.ff j i ne.symm) (H.fg j i ne.symm)).symm) ((comNet (H.fg i j ne).symm (H.gg j i ne.symm)).symm)
    Kp := fun σ i j ne s t _ ht => (comNet (H.fp σ i j ne t ht).symm (H.gp σ i j ne t ht).symm).symm
    Kp' := fun σ i j ne s t _ ht => (comNet (H.fp σ i j ne t ht).symm (H.gp σ i j ne t ht).symm).symm
    Wp := fun σ i j ne s t _ ht => (comW (H.fp σ i j ne t ht).symm (H.gp σ i j ne t ht).symm).symm
    pp := H.pp
    HK := fun i s _ => comNet (H.Hf i) (H.Hg i)
    HW := fun i s _ => comW (H.Hf i) (H.Hg i)
    Hp := H.Hp
    mK := fun n i l => ((kinetic H l).add (potential H l)).sub (number H fun s hs => mean_rate (H.mode i) ((H.mono l).trans hs))
    mW := fun n i l => (((kinetic H l).add (potential H l)).add (number H fun s hs => (μ_rate i (H.pos hs)).const_mul 2)).congr fun s hs => by
      change _ = G.W' i s
      unfold Waves.W' Waves.W Canonical.W P
      push_cast; module
    mp := fun σ n i l => (H.mp σ n i l).congr fun s _ => by
      change _ = (-(World.sg σ) * I * (((G.k * s : ℝ) : ℂ) / 2) : ℂ) • (G.K i s * G.p σ i s - G.p σ i s * G.K i s)
      push_cast; rfl
    mH := H.mH
    mb := fun n => by
      have d : ∀ s ∈ Icc (G.S n) (G.S (n + 1)), HasDerivWithinAt G.world.b (G.world.b' s) (Icc (G.S n) (G.S (n + 1))) s := fun s hs => by
        have p := H.pos hs.1
        have q : HasDerivAt (fun s => G.k * s) G.k s := by simpa using (hasDerivAt_id s).const_mul G.k
        have e : G.world.b = fun s => (G.k * s * (G.k * s))⁻¹ := by funext s; unfold World.b; rw [one_div, sq]; rfl
        rw [e]
        have ne : ((fun s => G.k * s) * fun s => G.k * s) s ≠ 0 := by change G.k * s * (G.k * s) ≠ 0; positivity
        refine ((q.mul q).inv ne).hasDerivWithinAt.congr_deriv ?_
        change -(G.k * (G.k * s) + G.k * s * G.k) / (G.k * s * (G.k * s)) ^ 2 = -(2 / s) * (1 / (G.k * s) ^ 2)
        field_simp; ring
      exact scale (H.smooth n _ _ d) d (H.mH n)
    md := H.md
    damp := fun n i l s hs u => by
      have hi := on l hs
      have p := H.pos hi
      have μ0 := H.μ0 hi
      obtain ⟨a, b, ab⟩ := H.signs hi
      have T := thins (H.pair i) a b (w := 2 * G.μ i s) (by positivity) (H.rest l hs) (A := 1 + G.world.T n s) (sub_add_cancel _ _).symm u
      change (inner ℂ ((1 + G.world.T n s) (G.W i s u)) (G.W' i s u)).re ≤ -(4 / 3 / s) * (inner ℂ (G.W i s u) ((1 + G.world.T n s) (G.W i s u))).re +
        1 / s * G.world.ε i s * (Real.sqrt (inner ℂ (G.W i s u) ((1 + G.world.T n s) (G.W i s u))).re * Real.sqrt (inner ℂ u ((1 + G.world.T n s) u)).re)
      change _ ≤ _ * (Real.sqrt (inner ℂ (G.W i s u) ((1 + G.world.T n s) (G.W i s u))).re * _) at T
      set X := Real.sqrt (inner ℂ (G.W i s u) ((1 + G.world.T n s) (G.W i s u))).re * Real.sqrt (inner ℂ u ((1 + G.world.T n s) u)).re with hX
      have X0 : 0 ≤ X := by positivity
      rw [fall H, inner_add_right, inner_smul_right, inner_smul_right, add_re, re_ofReal_mul, re_ofReal_mul, ε_is, show (inner ℂ ((1 + G.world.T n s) (G.W i s u)) (G.W i s u)).re = _ from inner_re_symm (𝕜 := ℂ) _ _]
      exact close_up p μ0 X0 ab T
    damp₁ := fun i s hs u => by
      have p := H.pos hs
      have μ0 := H.μ0 hs
      obtain ⟨a, b, ab⟩ := H.signs hs
      have T := thins₁ (H.pair i) a b (by positivity : 0 < 2 * G.μ i s) u
      change _ ≤ _ * (‖G.W i s u‖ * ‖u‖) at T
      have X0 : 0 ≤ ‖G.W i s u‖ * ‖u‖ := by positivity
      change (inner ℂ (G.W i s u) (G.W' i s u)).re ≤ -(4 / 3 / s) * ‖G.W i s u‖ ^ 2 + 1 / s * G.world.ε i s * (‖G.W i s u‖ * ‖u‖)
      have n1 : (inner ℂ (G.W i s u) (G.W i s u)).re = ‖G.W i s u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [fall H, inner_add_right, inner_smul_right, inner_smul_right, add_re, re_ofReal_mul, re_ofReal_mul, ε_is, n1]
      refine close_up p μ0 X0 ab (T.trans ?_)
      have := mul_nonneg a b
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) X0
    small := by change 3 / 2 * (6 * G.e) * G.ν + G.h / (G.k * G.S 0) ^ 2 ≤ 1 / 2; linarith
    calm := by change 3 / 2 * 8 * (6 * G.e) * G.ν + 2 * (G.h / (G.k * G.S 0) ^ 2) ≤ 1 / 12; linarith }
end

/-- **Time lasts for ever, with gravitational waves that can hold any number of quanta.** e/S² is the mean energy of a fresh wave of the size S relative to the background, and ν s² is the number of waves. Take any solution of
    the timeless constraint in which each wave is quiet when it comes in. The first waves and the matter may be in any state together. Then for all later sizes the state keeps its size, the energy of all waves on it
    dies out, each wave leaves its quiet state only by an amount that falls with the size at which it came in, and the mean of everything that Schrödinger's equation carries along settles. -/
theorem lasts (H : G.Holds) (weak : 6 * G.e * G.ν * (612 * (12 * G.k * G.e + 10) + 3 / 2) < 1) {o : ℕ} {x y : ℝ → E} (R : G.world.Run o x y) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ (∀ n, o ≤ n → ∀ s ∈ Icc (G.S n) (G.S (n + 1)), ‖x s‖ + ‖y s‖ ≤ Λ ∧ ‖G.world.T n s (x s)‖ ≤ Λ * s ^ (-(11 / 12) : ℝ)) ∧
      (∀ σ n i, o ≤ n → i ≤ n → ∀ s ∈ Icc (G.S n) (G.S (n + 1)), ‖(1 - G.p σ i s) (Circle.side x y σ s)‖ ≤ Λ * G.S i ^ (-(11 / 24) : ℝ)) ∧
      ∀ σ A a γ m, Unlimited.Notices G.world σ A a γ m → ∃ L : ℂ, ∀ n, o ≤ n → m ≤ n → ∀ s ∈ Icc (G.S n) (G.S (n + 1)),
        ‖inner ℂ (Circle.side x y σ s) (A s (Circle.side x y σ s)) - L‖ ≤ Λ * a * (γ * s ^ (-(1 / 4) : ℝ) + s ^ (-(11 / 12) : ℝ)) :=
  Limitless.one_time (holds H) (by unfold Bounded.coupling; change 6 * G.e * G.ν * ((432 * 1 + 180) * (2 * G.k * (6 * G.e) + 8 + 2) + 3 / 2) < 1; convert weak using 1; ring) R

#print axioms holds
#print axioms lasts
end Relic
