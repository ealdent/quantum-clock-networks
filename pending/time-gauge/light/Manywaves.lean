import Selectedbody
import Anystate

/- **All bodies in strong light change, and the number of the waves does not matter.** `Commontime.one_time` has a number `c b` for each body that depends on the waves: on how many there are and on how near their frequencies are to each other. For real light, with very many waves whose frequencies are very near each other, this number can be extremely small. Here the number `c` depends only on the kind of the body and on the highest frequency (`many_waves`). The time depends also on the lowest frequency and on the error. The number of quanta in a unit depends also on the whole strength of the interaction. None of them depends on the number of the waves, on the distances between their frequencies, on the state, or on the number of the bodies, except through the bounds for the strength of the interaction. These bounds add up the strengths of all waves. If very many waves act with phases that have nothing to do with each other, the sum can be much larger than the force that the matter feels, and then the number `c` is small again. What counts is the whole force of the light on the body (`strength`), and the bound is linear in it.

The state need not be exactly unchanging. It is enough that it hardly changes during the time `T` (`Anystate.Hardly`). A state that never changes is of this kind for all times (`Anystate.never_hardly`).

`Everylight` puts in the two conditions of `Stirring`, and it says what follows for the unchanging state itself.

What the histories do not show: quantities of two bodies together. -/
namespace Manywaves
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves drive)
open Waveclocks (Field law beside)
open Truelight (glow)
open Anystate (Hardly)
open Standstill Restless Onlyeven Eachbody Askeach Commontime Notalone Stirring Bodybound Selectedbody Partslight

universe u v

section words
variable {κ : Type u} [Countable κ] {β : Type} {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **How strongly the whole light acts on a body in the state `Φ`.** `glow` is the interaction of this body with all waves of `s`. It takes quanta out of the waves and puts quanta in. This is the square of the length of what it makes of `Φ`, so it is the mean of the square of the force on the body. All waves are added up with their phases. No frequency is singled out. -/
noncomputable def strength {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W) : ℝ := ‖glow (fun k => E (a k)) N s Φ‖ ^ 2

/-- **How strongly the light acts on a body in the selected histories `S` at the time `t`.** In the history `j` the light is the classical wave with the amplitudes `ρ j` and the phases `w j`. The body has the state `m j t (q j)` at this time, and the wave has the whole force `forced` on it. -/
noncomputable def lit {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (a : κ → Q →L[ℂ] Q) (f : κ → ℝ) (s : Finset κ) {J : Type} (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (m : J → ℝ → Q ≃ₗᵢ[ℂ] Q) (q : J → Q) (S : Finset J) (t : ℝ) : ℝ := ∑ j ∈ S, ‖χ j‖ ^ 2 * ‖forced a f s (fun j k => (ρ j k : ℂ) * w j k) t j (m j t (q j))‖ ^ 2

/-- The law of the body `b` in the classical wave of each history. By `Commontime.goes_on` the body is in the state `m j t (q j b)` at the time `t`. -/
def Laws (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) (f : κ → ℝ) (s : Finset κ) {J : Type} (w : J → κ → ℂ) (ρ : J → κ → ℝ) (b : β) (m : J → ℝ → Q b ≃ₗᵢ[ℂ] Q b) : Prop := ∀ j, Evolves (P b) (m j) (drive (a b) (fun k => -f k) s fun k => ρ j k * w j k)

/-- **All bodies change in one common time, as much as the light acts on them.**

* `common`: the histories are those of `Askeach.Common`. Each has one classical wave, every body has a state of its own in each of them, and each single body shows in them what it shows in `Φ`.
* `light`: at every time up to `T`, the whole light acts on each body in the histories as strongly as in `Φ`, up to `δ`.
* `moves`: in every selection `S` of the histories, some quantity of the body `b` with a size of at most one changes by more than `c b` times the strength of the light on this body in these histories, less `e b`, up to `δ`. The strength is taken at the time `T / 2`.
* `changes`: the same for all histories together, with the strength of the light in `Φ`. -/
structure Moved (c e : β → ℝ) (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W) (T δ : ℝ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Q b) : Prop where
  common : Common f R U g E a N s Φ T δ χ w ρ q
  light : ∀ b m, Laws P a f s w ρ b m → ∀ t, 0 ≤ t → t ≤ T → |lit (a b) f s χ w ρ m (fun j => q j b) Finset.univ t - strength (E b) (a b) N s Φ| ≤ δ
  moves : ∀ b m, Laws P a f s w ρ b m → ∀ S : Finset J, ∃ X : Q b →L[ℂ] Q b, ‖X‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c b * (lit (a b) f s χ w ρ m (fun j => q j b) S (T / 2) - e b) - δ < change U χ S (beside (E b X)) t
  changes : ∀ b, ∃ X : Q b →L[ℂ] Q b, ‖X‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c b * (strength (E b) (a b) N s Φ - e b) - δ < change U χ Finset.univ (beside (E b X)) t

/-- **The light and its coupling to the bodies.** The frequencies are between `lo` and `hi`. The coupling of the body `b` to all waves together is at most `A b`, and everything together acts on the light with a strength of at most `G`. Every force of the light on the body `b` is in the set `D b`. There can be any number of waves, and their frequencies can be equal or as near to each other as they like. -/
structure Between (lo hi G : ℝ) (A : β → ℝ) (D : ∀ b, Submodule ℝ (Q b →L[ℂ] Q b)) (f : κ → ℝ) (s : Finset κ) (a : ∀ b, κ → Q b →L[ℂ] Q b) (g : κ → W →L[ℂ] W) : Prop where
  low : ∀ k ∈ s, lo ≤ f k
  high : ∀ k ∈ s, f k ≤ hi
  body : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ A b
  total : ∑ k ∈ s, ‖g k‖ ≤ G
  forces : ∀ b, ∀ k ∈ s, ∀ z : ℂ, z • a b k + adjoint (z • a b k) ∈ D b

end words

/-- An error that is small enough. -/
theorem pick {δ x y z : ℝ} (δ0 : 0 < δ) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ x * ε ≤ δ / 4 ∧ y * ε ≤ δ ∧ z * ε ≤ δ / 2 := by
  have p : 0 < 4 * (1 + x + y + z) := by positivity
  have k : 4 * (1 + x + y + z) * (δ / (4 * (1 + x + y + z))) = δ := by field_simp
  have e0 : 0 < δ / (4 * (1 + x + y + z)) := div_pos δ0 p
  set ε := δ / (4 * (1 + x + y + z))
  have a := mul_nonneg x0 e0.le
  have b := mul_nonneg y0 e0.le
  have c := mul_nonneg z0 e0.le
  refine ⟨ε, e0, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The strength of the light in the histories and in the state differ by `r`. -/
theorem settle {c C r l S e δ y : ℝ} (c0 : 0 < c) (cC : c ≤ C) (r0 : 0 ≤ r) (near : -r ≤ l - S) (Cr : C * r ≤ δ / 2) (more : c / 2 * (l - e) - δ / 2 < y) : c / 2 * (S - e) - δ < y := by
  have k := mul_le_mul_of_nonneg_left near c0.le
  have p := mul_le_mul_of_nonneg_right cC r0
  have q := mul_nonneg c0.le r0
  linarith

section main
variable {K : Type} {Qk : K → Type*} [∀ i, NormedAddCommGroup (Qk i)] [∀ i, InnerProductSpace ℂ (Qk i)] [∀ i, CompleteSpace (Qk i)]

/-- **The bound for all light and all states at once.** There are finitely many kinds `i` of bodies. A body of the kind `i` has the energy `h i`, a coupling to the light of at most `A i`, and forces from the set `D i`. The highest frequency is `hi`. The numbers `c i` and `e i` are given.

For every lowest frequency `lo > 0` and every error `δ` there is a time `T`. For every strength `G` of the whole interaction there are a number `N₀` and a number `r > 0`. All this is fixed before anything is said about the waves, about the bodies, and about the state. Now take any light with finitely many waves and frequencies between `lo` and `hi`, any finite number of bodies of these kinds (`Bodies`), and any state `Φ` of all of it that changes by at most `r` during the time `T`, up to a phase, with waves measured in units of at least `N₀` quanta. Then there are finitely many histories as in `Moved`. They are a mixture that shows for each single body what `Φ` shows. -/
def Bound (h : ∀ i, Qk i →L[ℂ] Qk i) (D : ∀ i, Submodule ℝ (Qk i →L[ℂ] Qk i)) (A : K → ℝ) (hi : ℝ) (c e : K → ℝ) : Prop :=
  ∀ lo δ T₀ : ℝ, 0 < lo → 0 < δ → ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∀ G : ℝ, 0 ≤ G → ∃ (r : ℝ) (N₀ : ℕ), 0 < r ∧
    ∀ {κ : Type u} [Countable κ] [DecidableEq κ] {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {β : Type} [Fintype β] [DecidableEq β] (kind : β → K)
      (f : κ → ℝ) (s : Finset κ) (a : ∀ b, κ → Qk (kind b) →L[ℂ] Qk (kind b)) (E : ∀ b, (Qk (kind b) →L[ℂ] Qk (kind b)) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Qk (kind b) ≃ₗᵢ[ℂ] Qk (kind b)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
    Between lo hi G (fun b => A (kind b)) (fun b => D (kind b)) f s a g → Bodies E P (fun b => h (kind b)) a R g s → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → Hardly U Φ T r → (∀ k ∈ s, N₀ ≤ N k) →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Qk (kind b)),
      Moved (fun b => c (kind b)) (fun b => e (kind b)) f R U g E P a N s Φ T δ χ w ρ q

variable [∀ i, FiniteDimensional ℂ (Qk i)]

/-- **In every state that never or hardly changes, all bodies in light change in one common time, however many waves the light has.** The bodies have finitely many levels, and they answer to the forces of the light (`Stirring.Answer`). Then there is a number `c i > 0` for each kind of body with the property `Bound`. This number depends only on the energy `h i`, on the set `D i` of the forces, on the bound `A i` for the coupling, on the numbers of `Answer`, and on the highest frequency `hi`. -/
theorem many_waves [Fintype K] {h : ∀ i, Qk i →L[ℂ] Qk i} {D : ∀ i, Submodule ℝ (Qk i →L[ℂ] Qk i)} {A c₀ e : K → ℝ} {hi : ℝ} (A0 : ∀ i, 0 ≤ A i) (hi0 : 0 < hi) (c0 : ∀ i, 0 < c₀ i) (e0 : ∀ i, 0 ≤ e i) (ans : ∀ i, Answer (h i) (D i) (2 * A i) (c₀ i) (e i)) :
    ∃ c : K → ℝ, (∀ i, 0 < c i) ∧ Bound.{u, v} h D A hi c e := by
  choose c c1 all using fun i => works.{u} (A0 i) hi0 (c0 i) (e0 i) (ans i)
  refine ⟨fun i => c i / 2, fun i => half_pos (c1 i), fun lo δ T₀ lo0 δ0 => ?_⟩
  choose x x0 work using fun i => all i lo (δ / 2) lo0 (half_pos δ0)
  set T := max T₀ 1 + ∑ i, 2 * x i with hT
  have X0 : 0 ≤ ∑ i, 2 * x i := Finset.sum_nonneg fun i _ => by linarith [x0 i]
  have T1 : 1 ≤ T := (le_max_right T₀ 1).trans (by linarith)
  have T0 : 0 ≤ T := by linarith
  have TT : T₀ ≤ T := (le_max_left T₀ 1).trans (by linarith)
  have xT : ∀ i, 2 * x i ≤ T := fun i => by
    have := Finset.single_le_sum (f := fun i => 2 * x i) (fun i _ => by linarith [x0 i]) (Finset.mem_univ i)
    simp only at this
    linarith [le_max_right T₀ 1]
  refine ⟨T, TT, by linarith, fun G₀ G00 => ?_⟩
  set G := G₀ + ∑ i, A i with hGdef
  have AG : ∀ i, A i ≤ G := fun i => by linarith [Finset.single_le_sum (f := A) (fun i _ => A0 i) (Finset.mem_univ i)]
  have G0 : 0 ≤ G := add_nonneg G00 (Finset.sum_nonneg fun i _ => A0 i)
  have C0 : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => (c1 i).le
  have Cc : ∀ i, c i ≤ ∑ i, c i := fun i => Finset.single_le_sum (f := c) (fun i _ => (c1 i).le) (Finset.mem_univ i)
  obtain ⟨ε, ε0, εδ, n1, n2, n3⟩ := pick δ0 (x := 4 * T) (y := 12 * G + 1) (z := (∑ i, c i) * (12 * G + 1)) (by positivity) (by positivity) (by positivity)
  have p1 := Ownfiner.fine_pos T0 G0 ε0
  obtain ⟨y, η, y0, hy, n0, hη, he, hs⟩ := Ownfiner.fine_works T0 G0 ε0
  have G4 : 0 < 1 + 4 * G ^ 2 := by positivity
  set d := min (Ownfiner.fine T G ε) (ε / (1 + 4 * G ^ 2)) with hd
  have d0 : 0 < d := lt_min p1 (by positivity)
  have df : d ≤ Ownfiner.fine T G ε := min_le_left _ _
  have dl : d + 2 * G * (G * (2 * d)) ≤ ε := by
    have := (le_div_iff₀ G4).mp (min_le_right (Ownfiner.fine T G ε) (ε / (1 + 4 * G ^ 2)))
    rw [← hd] at this
    linarith
  -- the same numbers with the smaller error `d`
  have hy' : d ^ 2 + 2 * d ≤ y ^ 2 := by nlinarith
  have hη' : G * (2 * d + (d + y)) ≤ η := (mul_le_mul_of_nonneg_left (by linarith) G0).trans hη
  have hs' : 2 * T * η + 2 * T * d + d ≤ ε := by nlinarith
  obtain ⟨r, r0, there⟩ := Anystate.moving_hardly.{u, v} G0 d0
  obtain ⟨N₀, there⟩ := there T T0
  refine ⟨r, N₀, r0, fun {κ _ _ W _ _ _ β _ _} kind f s a E P R g U N Φ L B hU one rest big => ?_⟩
  have hG : ∑ k ∈ s, ‖g k‖ ≤ G := L.total.trans (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => A0 i])
  have aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G := fun b => (L.body b).trans (AG _)
  obtain ⟨J, _, χ, w, ρ, mov, str, _, lit₀, later⟩ := there f R U g N s Φ hU one rest big hG
  obtain ⟨I, _, χ', q, C, shows⟩ := divide_shows B T0 d0.le df dl y0 hy n0 hη he hs hU hG aG mov str lit₀
  have light : ∀ b m, Laws P a f s (fun x : J × I => w x.1) (fun x => ρ x.1) b m → ∀ t, 0 ≤ t → t ≤ T → |lit (a b) f s χ' (fun x : J × I => w x.1) (fun x => ρ x.1) m (fun j => q j b) Finset.univ t - strength (E b) (a b) N s Φ| ≤ (12 * G + 1) * ε := fun b m hm t t0 tT =>
    light_in_parts B T0 d0.le y0 hy' hη' he hs' (aG b) mov later (C.has b).own (fun j X => shows j b X) hm t0 tT
  have small : 4 * (T * ε) < δ / 2 := by linarith
  have moves : ∀ b m, Laws P a f s (fun x : J × I => w x.1) (fun x => ρ x.1) b m → ∀ S : Finset (J × I), ∃ X : Qk (kind b) →L[ℂ] Qk (kind b), ‖X‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c (kind b) / 2 * (lit (a b) f s χ' (fun x : J × I => w x.1) (fun x => ρ x.1) m (fun j => q j b) S (T / 2) - e (kind b)) - δ / 2 < change U χ' S (beside (E b X)) t := fun b m hm S =>
    selected_moves B C.waves ε0.le (C.has b) (work (kind b)) (L.body b) L.low L.high (L.forces b) hm (xT _) small S
  refine ⟨J × I, inferInstance, χ', fun x => w x.1, fun x => ρ x.1, q, C.weaker ε0.le εδ, fun b m hm t t0 tT => (light b m hm t t0 tT).trans n2, fun b m hm S => ?_, fun b => ?_⟩
  · obtain ⟨X, X1, t, t0, tT, more⟩ := moves b m hm S
    exact ⟨X, X1, t, t0, tT, by linarith⟩
  · choose m hm using fun x : J × I => Lawstands.wave_law (f := f) (B.energy b).1 (a b) s fun k => (ρ x.1 k : ℂ) * w x.1 k
    obtain ⟨X, X1, t, t0, tT, more⟩ := moves b m hm Finset.univ
    refine ⟨X, X1, t, t0, tT, ?_⟩
    have l := (abs_le.mp (light b m hm (T / 2) (by linarith) (by linarith))).1
    exact settle (c1 (kind b)) (Cc (kind b)) (by positivity) l (by rw [← mul_assoc]; exact n3) more

end main

#print axioms pick
#print axioms settle
#print axioms many_waves
end Manywaves
