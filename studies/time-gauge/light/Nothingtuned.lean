import Goesup
import Anymatter
import Anyenergy

/- **A closed universe in one state that never changes, in which no frequency has to fit the atom.** In `Movedatom` the light moves an atom in an unchanging universe. There the interaction is the usual approximation, in which atom and wave only exchange single quanta, the state is chosen with care, and a third wave has a frequency that makes up for the difference of two energies. Here nothing of this is needed. The atom acts on the wave with the full interaction, and the frequencies of the atom and of its wave are any numbers. The state is any state of atom and wave that never changes and has enough quanta (`always`), and such states exist (`there_is`). One number is still set to fit: a constant energy of the atom, which belongs to the energy of the state. The size of the universe is tied to a second wave, as in `Anymatter`. In the histories the light goes on, the size grows and shrinks, and the atom goes up and down. -/
namespace Nothingtuned
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap Stored Waveclocks Travels Atomlight Truecounts Truelight
open Populated Onestate Anymatter Morewaves
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip flip_small upper_sym upper_small)

section moves
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **How strongly a state ties a quantity `B` of the matter to `m` quanta of the wave `l`.** It is the size of the mean of `B` together with `m` quanta that are put into the wave. -/
noncomputable def tie (l : κ) (m : ℕ) (B : W →L[ℂ] W) (Φ : Field κ W) : ℝ := ‖⟪Φ, adjoint (take (W := W) (Finsupp.single l m)) (beside B Φ)⟫_ℂ‖

/-- **What is tied to a wave moves with it.** `B` is a quantity of the matter with values between `-1` and `1`. The state `Φ` ties it to `m` quanta of the wave `l`. Then its mean changes in the histories, by at least the size of the tie times the way that `m` steps of the wave have gone. -/
theorem tied_moves {B : W →L[ℂ] W} (sym : adjoint B = B) (small : ‖B‖ ≤ 1) {f : κ → ℝ} {k l : κ} {s : Finset κ} {S A D : W →L[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W} {T E ε : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} (H : Lives f k s S A D U Φ T E ε χ w) (hl : l ∈ s) (e0 : 0 ≤ ε) (m : ℕ) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    tie l m B Φ * (2 * |Real.sin (m * f l * t / 2)|) - 2 * (m * ε + ε) ≤ ∑ j, |shown B (U t (χ j)) - shown B (U 0 (χ j))| := by
  have len : ∀ t, ∑ j, ‖U t (χ j)‖ ^ 2 = 1 := fun t => by simpa only [LinearIsometryEquiv.norm_map] using H.chances
  have T0 : 0 ≤ T := t0.trans tT
  have b1 : ‖beside (κ := κ) B‖ ≤ 1 := (beside_norm B).trans small
  have free : ∀ i ∈ s, (adjoint (take (W := W) (Finsupp.single l m)) * beside B) * adjoint (hand (W := W) i) = adjoint (hand (W := W) i) * (adjoint (take (W := W) (Finsupp.single l m)) * beside B) := fun i _ => by
    rw [hand_take, mul_assoc, (beside_put B _).eq, ← mul_assoc, (put_com _ _).eq, mul_assoc]
  have norm : ‖adjoint (take (W := W) (Finsupp.single l m)) * beside (κ := κ) B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [ContinuousLinearMap.mul_apply, Anyroom.put_norm]
    exact (beside (κ := κ) B).le_of_opNorm_le b1 x
  have ties : ∀ t, 0 ≤ t → t ≤ T → ‖∑ j, ⟪U t (χ j), adjoint (hand (W := W) l ^ m) (beside B (U t (χ j)))⟫_ℂ - ⟪Φ, adjoint (take (W := W) (Finsupp.single l m)) (beside B Φ)⟫_ℂ‖ ≤ ε := fun t t0 tT => by
    rw [hand_pow]
    exact (H.same t t0 tT _ free).trans (mul_le_of_le_one_right e0 norm)
  have g0 := H.light 0 le_rfl T0 l hl
  simp only [mul_zero, show turn 0 = 1 by simp [turn], mul_one] at g0
  have r := Goesup.moved (V := Field κ W) (h := hand l) (P := beside B) (x := -f l * t) (Counters.hand_less l) (by rw [beside_star, sym]) b1 m (len 0) (len t) (fun j => H.phases j l) e0 g0 (H.light t t0 tT l hl) (ties 0 le_rfl T0) (ties t t0 tT)
  rwa [show (m : ℝ) * (-f l * t) / 2 = -(m * f l * t / 2) by ring, Real.sin_neg, abs_neg] at r

/-- Smaller errors are allowed. -/
theorem lives_more {f : κ → ℝ} {k : κ} {s : Finset κ} {S A D : W →L[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W} {T E ε ε' : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} (H : Lives f k s S A D U Φ T E ε χ w) (E0 : 0 ≤ E) (e0 : 0 ≤ ε) (le : ε ≤ ε') : Lives f k s S A D U Φ T E ε' χ w where
  phases := H.phases
  chances := H.chances
  same t t0 tT X hX := (H.same t t0 tT X hX).trans (mul_le_mul_of_nonneg_right le X.opNorm_nonneg)
  light t t0 tT i hi := (H.light t t0 tT i hi).trans (pow_le_pow_left₀ e0 le 2)
  size t t0 tT := (H.size t t0 tT).trans (mul_le_mul_of_nonneg_right le E0)
  full t t0 tT := (H.full t t0 tT).trans (mul_le_mul_of_nonneg_right le E0)

end moves

section any
variable {κ : Type*} [Countable κ]

/-- Smaller errors are allowed, with the size and the matter apart. -/
theorem goes_more [DecidableEq κ] {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {k : κ} {s : Finset κ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {g : κ → Q →L[ℂ] Q} {ρ : κ → ℝ} {C : ℕ} {U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {Φ : Field κ (Field Unit Q)} {T E ε ε' : ℝ} {J : Type} [Fintype J] {χ : J → Field κ (Field Unit Q)} {w : J → κ → ℂ} (H : Goes f k s P g ρ C U Φ T E ε χ w) (E0 : 0 ≤ E) (e0 : 0 ≤ ε) (le : ε ≤ ε') : Goes f k s P g ρ C U Φ T E ε' χ w :=
  ⟨lives_more H.1 E0 e0 le, H.2.1.imp fun _ q => ⟨q.1.trans (mul_le_mul_of_nonneg_right le E0), q.2⟩, fun t t0 tT m hm => (H.2.2 t t0 tT m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 e0) (mul_le_mul_of_nonneg_left le t0) 2)⟩

/-- The histories of a universe `world`, with the change of the quantities of the matter. -/
theorem goes_moves [DecidableEq κ] {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {k : κ} {s : Finset κ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {g : κ → Q →L[ℂ] Q} {ρ : κ → ℝ} {C : ℕ} {U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {Ψ : Field κ Q} {M K : ℕ} (K0 : K ≠ 0) {T E ε : ℝ} {J : Type} [Fintype J] {χ : J → Field κ (Field Unit Q)} {w : J → κ → ℂ} (H : Goes f k s P g ρ C U (world floor k M K Ψ) T E ε χ w) (e0 : 0 ≤ ε) {B : Q →L[ℂ] Q} (sym : adjoint B = B) (small : ‖B‖ ≤ 1) {l : κ} (hl : l ∈ s) {m M₀ : ℕ} (mM : m ≤ M₀) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    tie l m B Ψ * (2 * |Real.sin (m * f l * t / 2)|) - 2 * (M₀ + 1) * ε ≤ ∑ j, |shown (beside B) (U t (χ j)) - shown (beside B) (U 0 (χ j))| := by
  have v := tied_moves (B := beside (κ := Unit) B) (by rw [beside_star, sym]) ((beside_norm B).trans small) H.1 hl e0 m t0 tT
  have mM' : (m : ℝ) ≤ M₀ := by exact_mod_cast mM
  have b : 2 * (m * ε + ε) ≤ 2 * (M₀ + 1) * ε := by linarith [mul_le_mul_of_nonneg_right mM' e0]
  exact (sub_le_sub_left b _).trans ((congrArg (fun z : ℂ => ‖z‖ * (2 * |Real.sin (m * f l * t / 2)|) - 2 * (m * ε + ε)) (world_shows P k l M K0 B m Ψ)).symm.le.trans v)

/-- **The histories of the universe, with everything that changes in them.** The state of the universe is `world`, made from the state `Ψ` of matter and light. It is a mixture of histories in the sense of `Goes`. If `B` is a quantity of the matter with values between `-1` and `1`, then its mean changes from the time zero to the time `t` by at least `2 tie |sin (m f l t / 2)|`, added up over the histories and up to `ε`. Here `tie` says how strongly `Ψ` ties `B` to `m` quanta of the wave `l`. -/
def Changes [DecidableEq κ] {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (f : κ → ℝ) (k : κ) (s : Finset κ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (g : κ → Q →L[ℂ] Q) (ρ : κ → ℝ) (M K : ℕ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (Ψ : Field κ Q) (T ε : ℝ) (M₀ : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ), Goes f k s P g ρ (M + K) U (world floor k M K Ψ) T (2 * M + K + 1 / 2) ε χ w ∧
    ∀ B : Q →L[ℂ] Q, adjoint B = B → ‖B‖ ≤ 1 → ∀ l ∈ s, ∀ m ≤ M₀, ∀ t, 0 ≤ t → t ≤ T → tie l m B Ψ * (2 * |Real.sin (m * f l * t / 2)|) - ε ≤ ∑ j, |shown (beside B) (U t (χ j)) - shown (beside B) (U 0 (χ j))|

/-- **Whatever is tied to a wave changes in the histories.** This is `any_universe` with one statement more. `Ψ` is any state of any matter `Q` and of light that never changes. `B` is any quantity of the matter with values between `-1` and `1`, `l` is any wave of `s`, and `m` is a number of quanta up to `M₀`. The number `tie` says how strongly `Ψ` ties `B` to `m` quanta of the wave `l`. Then in the histories of the closed universe the mean of `B` changes from the time zero to the time `t` by at least `2 tie |sin (m f l t / 2)|`, up to `ε`. -/
theorem any_moves [DecidableEq κ] {T a ε : ℝ} (M₀ : ℕ) (T0 : 0 ≤ T) (a0 : 0 ≤ a) (e0 : 0 < ε) : ∃ (K N₀ : ℕ) (δ : ℝ), K ≠ 0 ∧ 0 < δ ∧ ∀ {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {k : κ} {s : Finset κ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {g : κ → Q →L[ℂ] Q} {N : κ → ℕ} {M : ℕ} {U' : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q} {U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {Ψ : Field κ Q} {ρ : κ → ℝ},
    f k = 2 → k ∈ s → g k = 0 → ∑ j ∈ s, ‖g j‖ ≤ a → (∀ j ∈ s, N₀ ≤ N j) → Evolves (law f P) U' (fun _ => glow g N s) → Evolves (law f (sizes P)) U (fun _ => glow (does g) N s) →
    ‖Ψ‖ = 1 → (∀ t, U' t Ψ = turn (-(2 * M) * t) • Ψ) → (∀ n, Ψ n ≠ 0 → n k = 0) → ρ k = 0 → (∀ j, |ρ j| ≤ 1) → (∀ j ∈ s, j ≠ k → ‖dim j (N j) Ψ - (ρ j : ℂ) • Ψ‖ ≤ δ) →
    (∀ t, U t (world floor k M K Ψ) = world floor k M K Ψ) ∧ Changes f k s P g ρ M K U Ψ T ε M₀ := by
  have M1 : (0 : ℝ) < 2 * (M₀ + 1) := by positivity
  have le : ε / (2 * (M₀ + 1)) ≤ ε := div_le_self e0.le (by linarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)])
  have e1 : 0 ≤ ε / (2 * (M₀ + 1)) := (div_pos e0 M1).le
  have e2 : 2 * (M₀ + 1) * (ε / (2 * (M₀ + 1))) = ε := by field_simp
  exact (any_universe (κ := κ) T0 a0 (div_pos e0 M1)).imp fun K h => h.imp fun N₀ h => h.imp fun δ ⟨K0, δ0, all⟩ => ⟨K0, δ0, fun two hk gk hG big hU' hU one rest empty ρk ρ1 near =>
    have a := all two hk gk hG big hU' hU one rest empty ρk ρ1 near
    ⟨a.1, a.2.imp fun J h => h.imp fun i h => h.imp fun χ h => h.imp fun w H => ⟨goes_more H (by positivity) e1 le, fun B sym small l hl m mM t t0 tT => by
      have v := goes_moves K0 H e1 sym small hl mM t0 tT
      rwa [e2] at v⟩⟩⟩

end any

section atom

/-- The strength of a strong wave is as sharp as one likes, in every state of the atom and the wave that never changes. -/
theorem sharp_enough {f₀ σ : ℝ} (ω a : ℝ) (f0 : 0 < f₀) (s0 : 0 < σ) (s1 : σ ≤ 1) {δ : ℝ} (δ0 : 0 < δ) : ∃ N₁ : ℕ, ∀ {κ : Type*} [Countable κ] {f : κ → ℝ} {l : κ} {N : κ → ℕ} {U' : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two} {Ψ : Field κ Two} {n₀ : κ →₀ ℕ} {E : ℝ},
    f l = f₀ → N₁ ≤ N l → Evolves (law f (Lawstands.beats ω)) U' (fun _ => glow (fun _ => flip a) N {l}) → ‖Ψ‖ = 1 → (∀ t, U' t Ψ = turn (-E * t) • Ψ) → (∀ n, Ψ n ≠ 0 → ∀ i, i ≠ l → n i = n₀ i) → f₀ * (σ * N l) ≤ E - energy f (n₀.erase l) →
    ‖dim l (N l) Ψ - ((√(min ((E - energy f (n₀.erase l)) / (f₀ * N l)) 1) : ℝ) : ℂ) • Ψ‖ ≤ δ := by
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((|ω| + 2 * |a|) / (f₀ * √σ * δ))
  have r0 : 0 < √σ := Real.sqrt_pos.mpr s0
  refine ⟨N₃ + 1, fun {κ} _ {f l N U' Ψ n₀ E} fl bl hU' one rest fixed hE => ?_⟩
  subst fl
  have Nl : N l ≠ 0 := by omega
  have Np : (0 : ℝ) < N l := by exact_mod_cast Nat.pos_of_ne_zero Nl
  refine (Goesup.sharp_strength hU' one rest fixed s0 s1 f0 Nl hE).trans ?_
  have big : (N₃ : ℝ) ≤ N l := by exact_mod_cast (by omega : N₃ ≤ N l)
  rw [div_le_iff₀ (by positivity)]
  have := (div_lt_iff₀ (by positivity)).mp (hN₃.trans_le big)
  linarith

/-- **In every state of the atom and a strong wave that never changes, the atom is tied to the wave.** For some number `m` of quanta, which is not too large, the chance to find the atom up is tied to `m` quanta of the wave. -/
theorem tied {f₀ ω a σ : ℝ} (f0 : 0 < f₀) (w0 : ω ≠ 0) (a0 : a ≠ 0) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ N₁ : ℕ, ∀ {κ : Type*} [Countable κ] {f : κ → ℝ} {l : κ} {N : κ → ℕ} {U' : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two} {Ψ : Field κ Two} {n₀ : κ →₀ ℕ} {E : ℝ},
    f l = f₀ → N₁ ≤ N l → Evolves (law f (Lawstands.beats ω)) U' (fun _ => glow (fun _ => flip a) N {l}) → ‖Ψ‖ = 1 → (∀ t, U' t Ψ = turn (-E * t) • Ψ) → (∀ n, Ψ n ≠ 0 → ∀ i, i ≠ l → n i = n₀ i) → f₀ * (σ * N l) ≤ E - energy f (n₀.erase l) →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ c₀ ≤ tie l m upper Ψ := by
  obtain ⟨c, c0, M₀, N₀, must⟩ := Backforth.must f0 w0 a0 s0 s1
  refine ⟨c, c0, M₀, N₀, fun {κ} _ {f l N U' Ψ n₀ E} fl bl hU' one rest fixed hE => ?_⟩
  subst fl
  refine (must (N l) bl _ _ _ (Inquanta.ladder hU' one rest fixed) hE).imp fun m h => ⟨h.1, h.2.1, ?_⟩
  rw [tie, ← hand_pow, Inquanta.tie_back fixed, RCLike.norm_conj]
  exact h.2.2

variable {κ : Type*} [Countable κ] {f : κ → ℝ}

/-- A constant energy `e` of the matter only adds to the energy of a state that never changes. -/
theorem adds {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {P P' : ℝ → Q ≃ₗᵢ[ℂ] Q} {e E : ℝ} (hP : ∀ t q, P' t q = turn (-e * t) • P t q) {H : ℝ → Field κ Q →L[ℂ] Field κ Q} {U U' : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q} (h : Evolves (law f P) U H) (h' : Evolves (law f P') U' H) {Ψ : Field κ Q} (rest : ∀ t, U t Ψ = turn (-E * t) • Ψ) (t : ℝ) : U' t Ψ = turn (-(E + e) * t) • Ψ := by
  have c := carried h h' 1 (c := -e) (fun t x => same fun n => by
    rw [ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, law_at, at_smul, law_at, hP, smul_comm]) (fun _ _ => rfl) t Ψ
  rw [ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, rest, smul_smul, ← turn_add] at c
  rw [c]
  congr 2
  ring

theorem beats_shift (e ω t : ℝ) (q : Two) : Oneatom.beats e ω t q = turn (-e * t) • Lawstands.beats ω t q := same fun b => by
  rw [at_smul, Oneatom.beats, Lawstands.beats, swing_at, swing_at, smul_smul, ← turn_add]
  congr 2
  split <;> ring

theorem shifted [DecidableEq κ] {k l : κ} (kl : k ≠ l) {ω a e E : ℝ} {N : κ → ℕ} {U' : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two} (hU' : Evolves (law f (Lawstands.beats ω)) U' fun _ => glow (fun _ => flip a) N {l}) {Ψ : Field κ Two} (rest : ∀ t, U' t Ψ = turn (-E * t) • Ψ) :
    ∃ U'' : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two, (Evolves (law f (Oneatom.beats e ω)) U'' fun _ => glow (only_l (flip a) l) N {k, l}) ∧ ∀ t, U'' t Ψ = turn (-(E + e) * t) • Ψ :=
  (Lawstands.true_law (f := f) (Oneatom.beats_cont e ω) (only_l (flip a) l) N {k, l}).imp fun U'' h => ⟨h.1, fun t => by
    have hV := h.1
    rw [glow_pair _ N kl] at hV
    exact adds (beats_shift e ω) hU' hV rest t⟩

/-- **The atom goes up and down in the histories of the universe.** The state of the universe is `world`, made from the state `Ψ` of atom and light. It is a mixture of histories in the sense of `Goes`: the light goes on, the size obeys Friedmann's equation, and the atom obeys Schrödinger's equation with the full force of the wave `l`, whose strength is `ρ`. The chance to find the atom up changes from the time zero to the time `t` by at least `c |sin (m f l t / 2)|`, added up over the histories and up to `ε`. -/
def Climbs [DecidableEq κ] (f : κ → ℝ) (k l : κ) (e ω a ρ : ℝ) (M K : ℕ) (U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)) (Ψ : Field κ Two) (T c ε : ℝ) (m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Two)) (w : J → κ → ℂ), Goes f k {k, l} (Oneatom.beats e ω) (only_l (flip a) l) (fun i => if i = l then ρ else 0) (M + K) U (world floor k M K Ψ) T (2 * M + K + 1 / 2) ε χ w ∧
    ∀ t, 0 ≤ t → t ≤ T → c * |Real.sin (m * f l * t / 2)| - ε ≤ ∑ j, |shown (beside upper) (U t (χ j)) - shown (beside upper) (U 0 (χ j))|

/-- What is tied to the wave goes up and down. -/
theorem climbs [DecidableEq κ] {k l : κ} {e ω a ρ : ℝ} {M K : ℕ} {U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)} {Ψ : Field κ Two} {T c ε : ℝ} {m M₀ : ℕ} (mM : m ≤ M₀) (h : c ≤ tie l m upper Ψ) (H : Changes f k {k, l} (Oneatom.beats e ω) (only_l (flip a) l) (fun i => if i = l then ρ else 0) M K U Ψ T ε M₀) : Climbs f k l e ω a ρ M K U Ψ T (2 * c) ε m :=
  H.imp fun J h1 => h1.imp fun i h2 => h2.imp fun χ h3 => h3.imp fun w H => ⟨H.1, fun t t0 tT => by
    have v := H.2 upper upper_sym upper_small l (Finset.mem_insert_of_mem (Finset.mem_singleton_self l)) m mM t t0 tT
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * |Real.sin (m * f l * t / 2)| by positivity)
    linarith⟩

omit [Countable κ] in
theorem pair_small [DecidableEq κ] {k l : κ} (kl : k ≠ l) (a : ℝ) : ∑ j ∈ {k, l}, ‖only_l (flip a) l j‖ ≤ |a| := by
  rw [Finset.sum_pair kl, only_l, only_l, if_neg kl, if_pos rfl, norm_zero, zero_add]
  exact flip_small a

omit [Countable κ] in
theorem in_pair [DecidableEq κ] {k l : κ} {p : κ → Prop} (hk : p k) (hl : p l) (j : κ) (hj : j ∈ ({k, l} : Finset κ)) : p j := by
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact hk
  · rwa [Finset.mem_singleton.mp hj]

omit [Countable κ] in
theorem one_strong [DecidableEq κ] {l : κ} {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (j : κ) : |if j = l then ρ else 0| ≤ 1 := by
  split
  · exact abs_le.mpr ⟨by linarith, r1⟩
  · simp

/-- **For each state of the atom and the light that never changes there is such a universe.** `U'` is the law of the atom and the light alone, with the full interaction `flip a` of the atom with the wave `l`. `Ψ` is any state of length one that this law only turns, with any energy `E`. All waves except `l` have fixed numbers of quanta `n₀`, and the wave `k` is empty. The energy that is left for the atom and the wave `l` is at least the share `σ` of the energy of `N l` quanta. `U` is the law of the universe with a size. In it the lower level of the atom has the further constant energy `e`, and `E + e` is an even number `2 M`. So the constant `e`, and with it the law `U`, belongs to the energy of the state. Then the state `world` of the universe never changes. For some number `m` of quanta between one and `M₀` the atom goes up and down in its histories in the sense of `Climbs`. -/
def Allstates [DecidableEq κ] (f : κ → ℝ) (k l : κ) (ω a σ : ℝ) (N : κ → ℕ) (T c ε : ℝ) (K M₀ : ℕ) : Prop :=
  ∀ (U' : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two) (U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)) (Ψ : Field κ Two) (n₀ : κ →₀ ℕ) (E e : ℝ) (M : ℕ),
    Evolves (law f (Lawstands.beats ω)) U' (fun _ => glow (fun _ => flip a) N {l}) → Evolves (law f (sizes (Oneatom.beats e ω))) U (fun _ => glow (does (only_l (flip a) l)) N {k, l}) →
    ‖Ψ‖ = 1 → (∀ t, U' t Ψ = turn (-E * t) • Ψ) → (∀ n, Ψ n ≠ 0 → ∀ i, i ≠ l → n i = n₀ i) → n₀ k = 0 → f l * (σ * N l) ≤ E - energy f (n₀.erase l) → E + e = 2 * M →
    (∀ t, U t (world floor k M K Ψ) = world floor k M K Ψ) ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ Climbs f k l e ω a √(min ((E - energy f (n₀.erase l)) / (f l * N l)) 1) M K U Ψ T c ε m

end atom

/-- **In every such universe the light moves the atom, and no frequency has to fit the atom.** The atom has any frequency `ω` except zero, its wave `l` has any frequency `f₀` above zero, and the strength `a` of the interaction is any number except zero. `σ` is a share between zero and one. Then there are a number `c₀ > 0` and a number `M₀`, which depend only on `f₀`, `ω`, `a` and `σ`. For every time `T` and every error `ε` there are numbers `K` and `N₁`. If both waves are measured in units of at least `N₁` quanta, then every state of the atom and the light that never changes, and that has at least the share `σ` of the energy of `N l` quanta in its wave, gives a closed universe that never changes and in whose histories the atom goes up and down (`Allstates`, `Climbs`). The wave `k` to which the size is tied has the frequency `2`, which is the frequency of the size in the same time. -/
theorem always {f₀ ω a σ : ℝ} (f0 : 0 < f₀) (w0 : ω ≠ 0) (a0 : a ≠ 0) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, ∀ {κ : Type*} [Countable κ] [DecidableEq κ] {T ε : ℝ}, 0 ≤ T → 0 < ε → ∃ K N₁ : ℕ, K ≠ 0 ∧
    ∀ {f : κ → ℝ} {k l : κ} {N : κ → ℕ}, f k = 2 → f l = f₀ → k ≠ l → N₁ ≤ N k → N₁ ≤ N l → Allstates f k l ω a σ N T c₀ ε K M₀ :=
  Exists.elim (tied f0 w0 a0 s0 s1) fun c ⟨c0, h⟩ => ⟨2 * c, by positivity, h.imp fun M₀ h => fun {κ} _ _ {T ε} T0 e0 =>
    Exists.elim h fun N₀ ties => Exists.elim (any_moves (κ := κ) (T := T) (a := |a|) M₀ T0 (abs_nonneg a) e0) fun K hK => Exists.elim hK fun N₂ hN => Exists.elim hN fun δ ⟨K0, δ0, all⟩ => Exists.elim (sharp_enough ω a f0 s0 s1 δ0) fun N₁ sharp =>
    ⟨K, max N₀ (max N₁ N₂), K0, fun {f k l N} two fl kl bk bl U' U Ψ n₀ E e M hU' hU one rest fixed empty hE sum =>
      have b0 : N₀ ≤ N l := (le_max_left _ _).trans bl
      have b1 : N₁ ≤ N l := (le_max_left _ _).trans ((le_max_right _ _).trans bl)
      have b2 : N₂ ≤ N l := (le_max_right _ _).trans ((le_max_right _ _).trans bl)
      have b3 : N₂ ≤ N k := (le_max_right _ _).trans ((le_max_right _ _).trans bk)
      have hE' : f₀ * (σ * N l) ≤ E - energy f (n₀.erase l) := by rw [← fl]; exact hE
      Exists.elim (ties fl b0 hU' one rest fixed hE') fun m ⟨m1, mM, tie⟩ =>
      Exists.elim (shifted (k := k) (e := e) kl hU' rest) fun U'' ⟨hU'', rest''⟩ =>
        have r : ∀ t, U'' t Ψ = turn (-(2 * M) * t) • Ψ := fun t => by rw [rest'', sum]
        have near' : ∀ j ∈ ({k, l} : Finset κ), j ≠ k → ‖dim j (N j) Ψ - ((if j = l then √(min ((E - energy f (n₀.erase l)) / (f l * N l)) 1) else 0 : ℝ) : ℂ) • Ψ‖ ≤ δ := in_pair (fun h => absurd rfl h) fun _ => by
          have q := sharp fl b1 hU' one rest fixed hE'
          rw [← fl] at q
          rwa [if_pos rfl]
        have b := all (Q := Two) (ρ := fun i => if i = l then √(min ((E - energy f (n₀.erase l)) / (f l * N l)) 1) else 0) two (Finset.mem_insert_self k {l}) (if_neg kl) (pair_small kl a) (in_pair b3 b2) hU'' hU one r (fun n hn => (fixed n hn k kl).trans empty) (if_neg kl) (one_strong (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (min_le_right _ _))) near'
        ⟨b.1, ⟨m, m1, mM, climbs mM tie b.2⟩⟩⟩⟩

section there
variable {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k l : κ}

omit [DecidableEq κ] in
/-- **There are such states of the atom and the light.** Only the wave `l` has quanta. The energy is between one half and three quarters of the energy of `N l` quanta. So the wave has fewer quanta than `N l`, and its strength is not the largest one. -/
theorem state_there (fl : 0 < f l) (ω a : ℝ) : ∃ N₁ : ℕ, ∀ N : κ → ℕ, N₁ ≤ N l → ∃ (U' : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two) (Ψ : Field κ Two) (E : ℝ), (Evolves (law f (Lawstands.beats ω)) U' fun _ => glow (fun _ => flip a) N {l}) ∧ ‖Ψ‖ = 1 ∧ (∀ t, U' t Ψ = turn (-E * t) • Ψ) ∧ (∀ n, Ψ n ≠ 0 → ∀ i, i ≠ l → n i = 0) ∧ f l * N l / 2 ≤ E ∧ E ≤ 3 / 4 * (f l * N l) ∧ 0 < f l * N l := by
  obtain ⟨N₁, hN⟩ := exists_nat_gt (8 * (f l + 2 * |a| + 1) / f l)
  refine ⟨N₁, fun N big => ?_⟩
  have large : 8 * (f l + 2 * |a| + 1) < f l * N l := by
    have := (div_lt_iff₀ fl).mp (hN.trans_le (by exact_mod_cast big : (N₁ : ℝ) ≤ N l))
    linarith
  obtain ⟨U₁, hU₁, E, hE, v, one, rest⟩ := Anyenergy.atom_near fl ω a (N l) ⌈5 / 8 * (N l : ℝ)⌉₊
  obtain ⟨U', hU', -⟩ := Lawstands.true_law (f := f) (Lawstands.beats_cont ω) (fun _ => flip a) N {l}
  have lo := mul_le_mul_of_nonneg_right (Nat.le_ceil (5 / 8 * (N l : ℝ))) fl.le
  have hi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ 5 / 8 * (N l : ℝ) by positivity)).le fl.le
  obtain ⟨h1, h2⟩ := abs_lt.mp hE
  have a0 := abs_nonneg a
  refine ⟨U', lay l v, E, hU', (lay_one v).trans one, fun t => ?_, lay_empty v, by linarith, by linarith, by linarith⟩
  have := more_rests (e := 0) (fun t q => by simp [turn]) hU₁ hU' rest t
  rwa [add_zero] at this

/-- Every energy is an even number up to one. -/
theorem even_near {E : ℝ} (E0 : 0 ≤ E) : ∃ M : ℕ, |2 * M - E| ≤ 1 := by
  refine ⟨⌊(E + 1) / 2⌋₊, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [Nat.lt_floor_add_one ((E + 1) / 2)]
  · linarith [Nat.floor_le (show 0 ≤ (E + 1) / 2 by linarith)]

/-- The strength of the wave, if its energy is between one half and three quarters of the largest one. -/
theorem strength_between {E F : ℝ} (F0 : 0 < F) (lo : F / 2 ≤ E) (hi : E ≤ 3 / 4 * F) : 1 / 2 ≤ √(min (E / F) 1) ^ 2 ∧ √(min (E / F) 1) ^ 2 ≤ 3 / 4 := by
  have a : 1 / 2 ≤ E / F := by rw [le_div_iff₀ F0]; linarith
  have b : E / F ≤ 3 / 4 := by rw [div_le_iff₀ F0]; linarith
  rw [Real.sq_sqrt (le_min (by linarith) zero_le_one)]
  exact ⟨le_min a (by norm_num), (min_le_left _ _).trans b⟩

omit [DecidableEq κ] in
/-- The law of the universe exists. -/
theorem law_there (e ω : ℝ) (g : κ → Two →L[ℂ] Two) (N : κ → ℕ) (s : Finset κ) : ∃ U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two), Evolves (law f (sizes (Oneatom.beats e ω))) U fun _ => glow (does g) N s :=
  (Lawstands.true_law (f := f) (R := sizes (Oneatom.beats e ω)) (Lawstands.field_cont (f := fun _ => -2) (Oneatom.beats_cont e ω)) (does g) N s).imp fun _ h => h.1

/-- **A closed universe with an atom and light in one state that never changes**, with nothing left out of the interaction. The law is `U`. It consists of the law of the waves, of the size and of the atom, and of the interaction `glow` of the atom with the wave `l`. The atom has the frequency `ω`, its lower level has the energy `e`, and it acts on the wave with the strength `a`. The state is `world`, made from a state `Ψ` of atom and light, and it never changes. `ρ` is the strength of the wave `l`, in units of the root of `N l` quanta. `Climbs` says what happens in the histories. -/
structure Whole (f : κ → ℝ) (k l : κ) (ω a : ℝ) (N : κ → ℕ) (T c ε : ℝ) (K m : ℕ) (e ρ : ℝ) (M : ℕ) (Ψ : Field κ Two) (U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)) : Prop where
  law_ : Evolves (law f (sizes (Oneatom.beats e ω))) U fun _ => glow (does (only_l (flip a) l)) N {k, l}
  one : ‖Ψ‖ = 1
  /-- The state never changes. -/
  still : ∀ t, U t (world floor k M K Ψ) = world floor k M K Ψ
  /-- The energy of the lower level is small. It makes the energy of atom and light an even number. -/
  small : |e| ≤ 1
  /-- The wave has fewer quanta than `N l`, and its strength is between `√(1 / 2)` and `√(3 / 4)`. -/
  strong : 1 / 2 ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ 3 / 4
  /-- The more quanta the wave has, the larger is the universe: the mean of its squared size is `2 M + K + 1 / 2`. -/
  large : f l * N l / 2 ≤ 2 * M + 1
  goes : Climbs f k l e ω a ρ M K U Ψ T c ε m

theorem whole_of {ω a T c ε E : ℝ} {N : κ → ℕ} {K M₀ M : ℕ} {Ψ : Field κ Two} {U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)} (hM : |2 * M - E| ≤ 1) (hU : Evolves (law f (sizes (Oneatom.beats (2 * M - E) ω))) U fun _ => glow (does (only_l (flip a) l)) N {k, l}) (one : ‖Ψ‖ = 1) (lo : f l * N l / 2 ≤ E) (hi : E ≤ 3 / 4 * (f l * N l)) (pos : 0 < f l * N l)
    (b : (∀ t, U t (world floor k M K Ψ) = world floor k M K Ψ) ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ Climbs f k l (2 * M - E) ω a √(min ((E - energy f ((0 : κ →₀ ℕ).erase l)) / (f l * N l)) 1) M K U Ψ T c ε m) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ Whole f k l ω a N T c ε K m (2 * M - E) √(min (E / (f l * N l)) 1) M Ψ U := by
  have z : E - energy f ((0 : κ →₀ ℕ).erase l) = E := by rw [Finsupp.erase_zero, show energy f 0 = 0 from Finsupp.sum_zero_index, sub_zero]
  rw [z] at b
  exact b.2.imp fun m h => ⟨h.1, h.2.1, hU, one, b.1, hM, strength_between pos lo hi, by linarith [(abs_le.mp hM).1], h.2.2⟩

/-- For given numbers of quanta there is such a universe, if every unchanging state of the atom and the light gives one. -/
theorem there_at {ω a T c ε : ℝ} {N : κ → ℕ} {K M₀ : ℕ} (all : Allstates f k l ω a (1 / 2) N T c ε K M₀)
    (state : ∃ (U' : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two) (Ψ : Field κ Two) (E : ℝ), (Evolves (law f (Lawstands.beats ω)) U' fun _ => glow (fun _ => flip a) N {l}) ∧ ‖Ψ‖ = 1 ∧ (∀ t, U' t Ψ = turn (-E * t) • Ψ) ∧ (∀ n, Ψ n ≠ 0 → ∀ i, i ≠ l → n i = 0) ∧ f l * N l / 2 ≤ E ∧ E ≤ 3 / 4 * (f l * N l) ∧ 0 < f l * N l) :
    ∃ (e ρ : ℝ) (M : ℕ) (Ψ : Field κ Two) (U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)) (m : ℕ), 1 ≤ m ∧ m ≤ M₀ ∧ Whole f k l ω a N T c ε K m e ρ M Ψ U :=
  Exists.elim state fun _ h => Exists.elim h fun Ψ h => Exists.elim h fun E ⟨hU', one, rest, only_l', lo, hi, pos⟩ =>
    Exists.elim (even_near (show 0 ≤ E by linarith)) fun M hM => Exists.elim (law_there (f := f) (2 * M - E) ω (only_l (flip a) l) N {k, l}) fun U hU =>
      ⟨2 * M - E, _, M, Ψ, U, whole_of hM hU one lo hi pos (all _ U Ψ 0 E _ M hU' hU one rest only_l' rfl (by rw [Finsupp.erase_zero, show energy f 0 = 0 from Finsupp.sum_zero_index]; linarith) (by ring))⟩

/-- **There are universes in which the light goes on, space grows and shrinks, and the atom goes up and down, with the full interaction and no frequency chosen to fit.** Take any field with a wave `l` of any frequency above zero and a wave `k` of the frequency `2`, any atom with two levels of different energies, and any strength `a` of the interaction except zero. For all large numbers of quanta there is a universe in the sense of `Whole`. It has one state, and this state never changes. The number `c₀ > 0`, which says how much the atom goes up and down, does not depend on the time `T`, the error `ε` and the numbers of quanta. -/
theorem there_is (kl : k ≠ l) (two : f k = 2) (fl : 0 < f l) {ω a : ℝ} (w0 : ω ≠ 0) (a0 : a ≠ 0) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, ∀ {T ε : ℝ}, 0 ≤ T → 0 < ε → ∃ K N₁ : ℕ, K ≠ 0 ∧ ∀ N : κ → ℕ, N₁ ≤ N k → N₁ ≤ N l →
    ∃ (e ρ : ℝ) (M : ℕ) (Ψ : Field κ Two) (U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)) (m : ℕ), 1 ≤ m ∧ m ≤ M₀ ∧ Whole f k l ω a N T c₀ ε K m e ρ M Ψ U :=
  Exists.elim (always (ω := ω) (a := a) (σ := 1 / 2) fl w0 a0 (by norm_num) (by norm_num)) fun c₀ ⟨c0, h⟩ => ⟨c₀, c0, h.imp fun M₀ h => fun {T ε} T0 e0 =>
    Exists.elim (h (κ := κ) (T := T) (ε := ε) T0 e0) fun K h => Exists.elim h fun N₁ ⟨K0, all⟩ => Exists.elim (state_there (f := f) fl ω a) fun N₂ states =>
      ⟨K, max N₁ N₂, K0, fun N bk bl => there_at (all two rfl kl ((le_max_left _ _).trans bk) ((le_max_left _ _).trans bl)) (states N ((le_max_right _ _).trans bl))⟩⟩

end there

#print axioms tied_moves
#print axioms lives_more
#print axioms goes_more
#print axioms goes_moves
#print axioms any_moves
#print axioms sharp_enough
#print axioms tied
#print axioms adds
#print axioms beats_shift
#print axioms shifted
#print axioms climbs
#print axioms pair_small
#print axioms in_pair
#print axioms one_strong
#print axioms always
#print axioms state_there
#print axioms even_near
#print axioms strength_between
#print axioms law_there
#print axioms whole_of
#print axioms there_at
#print axioms there_is
end Nothingtuned
