import Everymatter
import Enoughstates
import Tieduniverse
import Twobodies
import Sharpstates

/- **Every kind of matter with finitely many levels has a closed universe with strong light, in one state that never changes.** `Tieduniverse` shows this for an atom with two levels. Here the matter is anything with finitely many levels, any energy `h` and any interaction `g` with one wave (`strong_there`). So theorems about all unchanging states with strong light are not empty, whatever the matter is. A constant energy `e` of the matter is set to fit, and its size is at most one. -/
namespace Strongstate
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn turn_add)
open Inlight (Evolves)
open Waveclocks (Field law beside energy energy_one)
open Truecounts (dim)
open Truelight (glow)
open Populated (sizes does)
open Onestate (only_l)
open Stored (only)
open Anymatter (world floor floors world_rests floor_does floor_back)
open Tieduniverse (Strong strong_world)

section matter
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

theorem turn_ne (x : ℝ) : turn x ≠ 0 := fun h => by
  have := OneTime.turn_norm x
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The law `P` with a further constant energy `e`. -/
noncomputable def later (e : ℝ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (t : ℝ) : Q ≃ₗᵢ[ℂ] Q where
  toLinearEquiv := (P t).toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℂ Q (turn (-e * t)) (turn_ne _))
  norm_map' q := by
    show ‖turn (-e * t) • P t q‖ = ‖q‖
    rw [norm_smul, OneTime.turn_norm, one_mul, LinearIsometryEquiv.norm_map]

omit [CompleteSpace Q] in
theorem later_at (e : ℝ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (t : ℝ) (q : Q) : later e P t q = turn (-e * t) • P t q := rfl

omit [CompleteSpace Q] in
theorem later_cont {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (cont : ∀ q, Continuous fun t => P t q) (e : ℝ) (q : Q) : Continuous fun t => later e P t q := by
  simp only [later_at]
  exact (Lawstands.turn_cont (-e)).smul (cont q)

/-- `P` is the law of matter that is alone and has the constant energy `h`. -/
def Lone (h : Q →L[ℂ] Q) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) : Prop := Evolves (fun _ => LinearIsometryEquiv.refl ℂ Q) P fun _ => h

/-- Such a law is continuous and does the same at every time. -/
theorem Lone.good {h : Q →L[ℂ] Q} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (l : Lone h P) : (∀ q, Continuous fun t => P t q) ∧ ∀ s t q, P (s + t) q = P s (P t q) := by
  obtain ⟨P', hP', cont, group⟩ := Lawstands.fixed_law (U₀ := fun _ => LinearIsometryEquiv.refl ℂ Q) (fun _ => continuous_const) (l.sym 0)
  obtain rfl := Lawstands.one_law l hP'
  exact ⟨cont, group fun _ _ _ => rfl⟩

/-- Matter with finitely many levels has a state with a sharp energy. -/
theorem level [FiniteDimensional ℂ Q] [Nontrivial Q] {h : Q →L[ℂ] Q} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (l : Lone h P) : ∃ (c : ℝ) (q : Q), ‖q‖ = 1 ∧ (c : ℂ) • q = h q ∧ ∀ t, P t q = turn (-c * t) • q := by
  have s : ∀ x y, ⟪h x, y⟫_ℂ = ⟪x, h y⟫_ℂ := fun x y => by rw [← adjoint_inner_right, l.sym 0]
  have := FiniteDimensional.proper ℂ Q
  obtain ⟨μ, v, v0, hv⟩ := Sharpstates.one s fun r => ((isCompact_closedBall (0 : Q) r).image h.continuous).totallyBounded
  have real : ((μ.re : ℝ) : ℂ) = μ := by
    have k := s v v
    rw [hv, inner_smul_left, inner_smul_right] at k
    exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ (inner_self_ne_zero.mpr v0) k)
  have e : h v = ((μ.re : ℝ) : ℂ) • v := by rw [real, hv]
  have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr v0
  have e' : h (((‖v‖⁻¹ : ℝ) : ℂ) • v) = ((μ.re : ℝ) : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v) := by rw [map_smul, e, smul_comm]
  refine ⟨μ.re, ((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, e'.symm, fun t => ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  · have := Lawstands.sharp_rests l e' (p := fun _ => 1) (fun t => by rw [one_smul]; rfl) t
    rwa [mul_one] at this

/-- **Matter and one wave with about as many quanta as one likes, in a state that never changes.** -/
theorem near [FiniteDimensional ℂ Q] [Nontrivial Q] {h : Q →L[ℂ] Q} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (lone : Lone h P) (g : Q →L[ℂ] Q) {f₀ : ℝ} (f0 : 0 < f₀) (N n : ℕ) :
    ∃ U : ℝ → Field Unit Q ≃ₗᵢ[ℂ] Field Unit Q, (Evolves (law (fun _ => f₀) P) U fun _ => glow (fun _ => g) (fun _ => N) {()}) ∧
      ∃ E : ℝ, |E - n * f₀| < ‖h‖ + 2 * ‖g‖ + 1 ∧ ∃ Φ : Field Unit Q, ‖Φ‖ = 1 ∧ ∀ t, U t Φ = turn (-E * t) • Φ := by
  obtain ⟨cont, group⟩ := lone.good
  obtain ⟨U, hU, -, -⟩ := Lawstands.true_law (κ := Unit) (f := fun _ => f₀) cont (fun _ => g) (fun _ => N) {()}
  obtain ⟨c, q, one, hq, turns⟩ := level lone
  have dense := Enoughstates.enough cont group (Enoughstates.one_box (f := fun _ => f₀) f0) hU
  have cs : |c| ≤ ‖h‖ := by
    have := h.le_opNorm q
    rwa [← hq, norm_smul, Complex.norm_real, one, mul_one, mul_one] at this
  have x1 : ‖only (Finsupp.single () n) q‖ = 1 := by rw [Uneventful.only_norm, one]
  obtain ⟨E, near, Φ, h1, h2⟩ := Anyenergy.near_energy (V := Field Unit Q) hU dense (x := only (Finsupp.single () n) q) (e := n * f₀ + c) (r := 2 * ‖g‖ + 1) (fun t => by
    rw [Atomlight.law_only, turns, Atomlight.only_smul, smul_smul, ← turn_add, energy_one]
    congr 2; ring) x1 (by
    have := Inquanta.glow_small g (fun _ : Unit => N) () (only (Finsupp.single () n) q)
    rw [x1, mul_one] at this
    linarith)
  refine ⟨U, hU, E, ?_, Φ, h1, h2⟩
  have : E - n * f₀ = E - (n * f₀ + c) + c := by ring
  rw [this]
  linarith [abs_add_le (E - (n * f₀ + c)) c]

end matter

section world_
variable {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k l : κ} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- **For all large numbers of quanta there is a closed universe with this matter and strong light, in one state that never changes.** The matter has the energy `h` and a constant energy `e`, and it acts on the wave `l` by `g`. The wave `k` has the frequency `2` of the size. The wave `l` has at least one half of the largest strength (`Tieduniverse.Strong`). -/
theorem strong_there [FiniteDimensional ℂ Q] [Nontrivial Q] {h : Q →L[ℂ] Q} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (lone : Lone h P) (g : Q →L[ℂ] Q) (kl : k ≠ l) (two : f k = 2) (fl : 0 < f l) {K : ℕ} (K0 : K ≠ 0) :
    ∃ N₁ : ℕ, ∀ N : κ → ℕ, N₁ ≤ N l → ∃ (e : ℝ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (M : ℕ) (Ψ : Field κ Q), |e| ≤ 1 ∧ Strong f k l (later e P) g N U (world floor k M K Ψ) := by
  obtain ⟨N₁, hN⟩ := exists_nat_gt (8 * (f l + (‖h‖ + 2 * ‖g‖) + 1) / f l)
  obtain ⟨N₂, sharp⟩ := Everymatter.sharp_enough (h := h) (g := g) (f₀ := f l) (σ := 1 / 2) fl (by norm_num) (by norm_num) (δ := 1 / 10) (by norm_num)
  refine ⟨max N₁ N₂, fun N big => ?_⟩
  have large : 8 * (f l + (‖h‖ + 2 * ‖g‖) + 1) < f l * N l := by
    have := (div_lt_iff₀ fl).mp (hN.trans_le (by exact_mod_cast (le_max_left _ _).trans big : (N₁ : ℝ) ≤ N l))
    linarith
  obtain ⟨cont, group⟩ := lone.good
  obtain ⟨U₁, hU₁, E, hE, v, one, rest⟩ := near lone g fl (N l) ⌈5 / 8 * (N l : ℝ)⌉₊
  obtain ⟨U', hU', -⟩ := Lawstands.true_law (f := f) cont (fun _ => g) N {l}
  have lo := mul_le_mul_of_nonneg_right (Nat.le_ceil (5 / 8 * (N l : ℝ))) fl.le
  have hi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ 5 / 8 * (N l : ℝ) by positivity)).le fl.le
  obtain ⟨h1, h2⟩ := abs_lt.mp hE
  have a0 : 0 ≤ ‖h‖ + 2 * ‖g‖ := by positivity
  have rest' : ∀ t, U' t (Morewaves.lay l v) = turn (-E * t) • Morewaves.lay l v := fun t => by
    have := Morewaves.more_rests (e := 0) (fun t q => by simp [turn]) hU₁ hU' rest t
    rwa [add_zero] at this
  have one' : ‖Morewaves.lay (κ := κ) l v‖ = 1 := (Morewaves.lay_one v).trans one
  have E1 : f l * N l / 2 ≤ E := by linarith
  have E2 : E ≤ 3 / 4 * (f l * N l) := by linarith
  have z : E - energy f ((0 : κ →₀ ℕ).erase l) = E := by rw [Finsupp.erase_zero, show energy f 0 = 0 from Finsupp.sum_zero_index, sub_zero]
  have near' := sharp (E := E) (n₀ := 0) rfl ((le_max_right _ _).trans big) (Twobodies.law_back lone) hU' one' rest' (Morewaves.lay_empty v) (by rw [z]; linarith)
  rw [z] at near'
  obtain ⟨M, hM⟩ := Nothingtuned.even_near (show 0 ≤ E by linarith)
  obtain ⟨U'', hU'', rest''⟩ := Everymatter.shifted (k := k) (P' := later (2 * M - E) P) kl cont (fun t q => rfl) hU' rest'
  obtain ⟨U, hU, -⟩ := Lawstands.true_law (f := f) (R := sizes (later (2 * M - E) P)) (Lawstands.field_cont (f := fun _ => -2) (later_cont cont _)) (does (only_l g l)) N {k, l}
  refine ⟨2 * M - E, U, M, Morewaves.lay l v, hM, strong_world kl one' M K0 (by linarith) E1 E2 near' hU fun t => ?_⟩
  have w := world_rests (floors (later (2 * M - E) P) 0) two (if_neg kl) (fun j m q => floor_does (only_l g l j) m q) (floor_back (only_l g l)) hU'' hU rest'' M K t
  rw [w, show (2 * (M : ℝ) - (E + (2 * M - E))) * t = 0 by ring, show turn 0 = 1 by simp [turn], one_smul]

end world_

#print axioms turn_ne
#print axioms later_at
#print axioms later_cont
#print axioms Lone.good
#print axioms level
#print axioms near
#print axioms strong_there
end Strongstate
