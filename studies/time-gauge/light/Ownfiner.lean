import Owndivided

/- **In every state that never changes, the matter has a state of its own in each history.** `Owndivided.divided` divides the histories of `Populated.Moving`. Here the errors are chosen (`fine`), and the theorem is stated for the two cases: light and matter in a box (`finer_box`, `own_there_box`) and a closed universe with a size (`finer`, `own_there`). The matter has finitely many levels and any law of its own that is continuous in time. -/
namespace Ownfiner
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves drive)
open Waveclocks (Field law beside)
open Atomlight (beside_norm)
open Truelight (glow)
open Friedmann (step)
open Onlyeven (Inside inside_self inside_beside)
open Populated (Moving sizes does)
open Ownstate (Owned)
open Owndivided (divided)

section numbers

/-- **How small the error of the histories has to be**, so that after the division all errors are at most `ε` up to the time `T`, if the matter acts on the light with a strength of at most `G`. -/
noncomputable def fine (T G ε : ℝ) : ℝ := min (min (ε / (8 * (G + 1) * (2 * T + 1))) ((ε / (8 * (G + 1) * (2 * T + 1))) ^ 2 / 3)) 1

variable {T G ε : ℝ}

theorem fine_pos (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : 0 < fine T G ε := by
  have y0 : 0 < ε / (8 * (G + 1) * (2 * T + 1)) := by positivity
  exact lt_min (lt_min y0 (by positivity)) one_pos

/-- The numbers that `Owndivided.divided` asks for. -/
theorem fine_works (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ y η : ℝ, 0 ≤ y ∧ fine T G ε ^ 2 + 2 * fine T G ε ≤ y ^ 2 ∧ 0 ≤ η ∧ G * (2 * fine T G ε + (fine T G ε + y)) ≤ η ∧ η ≤ ε ∧ 2 * T * η + 2 * T * fine T G ε + fine T G ε ≤ ε := by
  have D0 : 0 < 8 * (G + 1) * (2 * T + 1) := by positivity
  set y := ε / (8 * (G + 1) * (2 * T + 1)) with hy
  have y0 : 0 < y := by positivity
  have eD : ε = 8 * (G + 1) * (2 * T + 1) * y := by rw [hy]; field_simp
  have p := fine_pos T0 G0 e0
  set d := fine T G ε with hd
  have d1 : d ≤ 1 := min_le_right _ _
  have dy : d ≤ y := (min_le_left _ _).trans (min_le_left _ _)
  have d3 : d ≤ y ^ 2 / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have Gd : G * d ≤ G * y := mul_le_mul_of_nonneg_left dy G0
  have h1 : G * (2 * d + (d + y)) ≤ 4 * G * y := by linarith
  have Td : T * d ≤ T * y := mul_le_mul_of_nonneg_left dy T0
  have Tη : T * (G * (2 * d + (d + y))) ≤ T * (4 * G * y) := mul_le_mul_of_nonneg_left h1 T0
  have a1 : 0 ≤ G * y := by positivity
  have a2 : 0 ≤ T * y := by positivity
  have a3 : 0 ≤ T * (G * y) := by positivity
  refine ⟨y, G * (2 * d + (d + y)), y0.le, by nlinarith, by positivity, le_rfl, ?_, ?_⟩
  · rw [eD]
    nlinarith
  · rw [eD]
    nlinarith

end numbers

section lifts
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q}

omit [CompleteSpace Q] in
/-- A law of the matter turns every quantity of the matter into a quantity of the matter. -/
theorem turned_back (ν : Q ≃ₗᵢ[ℂ] Q) (X : Q →L[ℂ] Q) : ∃ X' : Q →L[ℂ] Q, ∀ v, X (ν v) = ν (X' v) :=
  ⟨(ν.symm.toContinuousLinearEquiv : Q →L[ℂ] Q) * X * (ν.toContinuousLinearEquiv : Q →L[ℂ] Q), fun _ => (ν.apply_symm_apply _).symm⟩

omit [Countable κ] in
/-- In a box, the law of the matter in a classical wave exists (`Lawstands.wave_law`). -/
theorem lift_box (hP : ∀ v, Continuous fun t => P t v) (a : κ → Q →L[ℂ] Q) (s : Finset κ) (c : κ → ℂ) : ∃ μ : ℝ → Q ≃ₗᵢ[ℂ] Q, Evolves P μ (drive a (fun k => -f k) s c) ∧ ∀ (t : ℝ) (X : Q →L[ℂ] Q), ∃ X' : Q →L[ℂ] Q, ∀ z, X (μ t z) = μ t (X' z) := by
  obtain ⟨ν, hν⟩ := Lawstands.wave_law (f := f) hP a s c
  exact ⟨ν, hν, fun t X => turned_back (ν t) X⟩

omit [Countable κ] in
/-- In a closed universe, the law of the matter in a classical wave goes on beside the size, and the size does not change what the matter shows. -/
theorem lift_universe (hP : ∀ v, Continuous fun t => P t v) (a : κ → Q →L[ℂ] Q) (s : Finset κ) (c : κ → ℂ) (c1 : ∀ k, ‖c k‖ ≤ 1) : ∃ μ : ℝ → Field Unit Q ≃ₗᵢ[ℂ] Field Unit Q, Evolves (sizes P) μ (drive (fun k => beside (κ := Unit) (a k)) (fun k => -f k) s c) ∧
    ∀ (t : ℝ) (X : Q →L[ℂ] Q), ∃ X' : Q →L[ℂ] Q, ∀ z, beside (κ := Unit) X (μ t z) = μ t (beside X' z) := by
  obtain ⟨ν, hν⟩ := Lawstands.wave_law (f := f) hP a s c
  refine ⟨sizes ν, Populated.beside_size c1 hν, fun t X => ?_⟩
  obtain ⟨X', h⟩ := turned_back (ν t) X
  exact ⟨X', fun z => Ownmoves.law_beside h z⟩

end lifts

section main
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)}
  {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {T G ε : ℝ}

/-- **Every history can be divided until the matter has a state of its own**, for matter that is a part of something larger. This is `Owndivided.divided` with the error `fine T G ε` for the histories. The histories `χ j` are a mixture in moving light up to this error. Then the parts `χ' (j, i)` of the histories are a mixture of the kind `Owned` up to the error `ε`: in the part `(j, i)` the waves have the phases and amplitudes of the history `j`, and the matter is in the state `q (j, i)` at the time zero. The parts of a history add up to it, and so do their chances. -/
theorem finer_inside (hE : Inside E) (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) (hU : Evolves (law f R) U fun _ => glow (fun k => E (a k)) N s)
    (lift : ∀ c : κ → ℂ, (∀ k, ‖c k‖ ≤ 1) → ∃ μ : ℝ → W ≃ₗᵢ[ℂ] W, Evolves R μ (drive (fun k => E (a k)) (fun k => -f k) s c) ∧ ∀ (t : ℝ) (X : Q →L[ℂ] Q), ∃ X' : Q →L[ℂ] Q, ∀ z, E X (μ t z) = μ t (E X' z))
    (hG : ∑ k ∈ s, ‖a k‖ ≤ G) (h : Moving f R U (fun k => E (a k)) N s Φ T (fine T G ε) χ w ρ) :
    ∃ (I : Type) (_ : Fintype I) (χ' : J × I → Field κ W) (q : J × I → Q), Owned f R U E a N s Φ T ε χ' (fun x => w x.1) (fun x => ρ x.1) q ∧ (∀ j, ∑ i, ‖χ' (j, i)‖ ^ 2 = ‖χ j‖ ^ 2) ∧ ∀ j, ∑ i, χ' (j, i) = χ j := by
  obtain ⟨y, η, y0, hy, n0, hη, he, hs⟩ := fine_works T0 G0 e0
  obtain ⟨q, own, sq, add⟩ := divided hE T0 (fine_pos T0 G0 e0).le y0 hy n0 hη he hs hU lift hG h
  exact ⟨Fin (Module.finrank ℂ Q), inferInstance, _, q, own, sq, add⟩

end main

section cases
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] {T G ε : ℝ}

/-- **A closed universe: every history can be divided until the matter has a state of its own.** The universe has a size, light and matter with finitely many levels. `P` is the law of the matter alone, continuous in time, and `a k` is what the matter does when it takes a quantum out of the wave `k`, with `∑ ‖a k‖ ≤ G`. For a time `T` and an error `ε` there is an error `ε₁` such that every mixture of histories in moving light up to `ε₁` (`Populated.Moving`) can be divided into a mixture of the kind `Owned` up to `ε`.

In the part `χ' (j, i)` of the history `χ j` the waves have the phases and amplitudes of this history, the matter is in the state `q (j, i)` at the time zero whatever the size and the light do, and the matter and the size obey Schrödinger's equation with the force of the classical wave. The parts together show of the matter what the state `Φ` shows. The parts of a history add up to it, and their chances add up to its chance. -/
theorem finer (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q), (∀ v, Continuous fun t => P t v) →
    ∀ (f : κ → ℝ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ (Field Unit Q)) (J : Type) [Fintype J] (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ) (ρ : J → κ → ℝ),
    ∑ k ∈ s, ‖a k‖ ≤ G → (Evolves (law f (sizes P)) U fun _ => glow (does a) N s) → Moving f (sizes P) U (does a) N s Φ T ε₁ χ w ρ →
    ∃ (I : Type) (_ : Fintype I) (χ' : J × I → Field κ (Field Unit Q)) (q : J × I → Q), Owned f (sizes P) U (fun B => beside B) a N s Φ T ε χ' (fun x => w x.1) (fun x => ρ x.1) q ∧ (∀ j, ∑ i, ‖χ' (j, i)‖ ^ 2 = ‖χ j‖ ^ 2) ∧ ∀ j, ∑ i, χ' (j, i) = χ j :=
 by
  refine ⟨fine T G ε, fine_pos T0 G0 e0, fun P hP f U a N s Φ J _ χ w ρ hG hU h => ?_⟩
  have e : does a = fun k => beside (κ := Unit) (a k) := rfl
  rw [e] at hU h
  exact finer_inside (W := Field Unit Q) (E := fun B : Q →L[ℂ] Q => beside (κ := Unit) B) (R := sizes P) (U := U) (a := a) (N := N) (s := s) (Φ := Φ) (χ := χ) (w := w) (ρ := ρ) inside_beside T0 G0 e0 hU (fun c c1 => lift_universe hP a s c c1) hG h

/-- **Light and matter in a box: every history can be divided until the matter has a state of its own.** The same as `finer` without the size of the universe. -/
theorem finer_box (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q), (∀ v, Continuous fun t => P t v) →
    ∀ (f : κ → ℝ) (U : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ Q) (J : Type) [Fintype J] (χ : J → Field κ Q) (w : J → κ → ℂ) (ρ : J → κ → ℝ),
    ∑ k ∈ s, ‖a k‖ ≤ G → (Evolves (law f P) U fun _ => glow a N s) → Moving f P U a N s Φ T ε₁ χ w ρ →
    ∃ (I : Type) (_ : Fintype I) (χ' : J × I → Field κ Q) (q : J × I → Q), Owned f P U (fun B => B) a N s Φ T ε χ' (fun x => w x.1) (fun x => ρ x.1) q ∧ (∀ j, ∑ i, ‖χ' (j, i)‖ ^ 2 = ‖χ j‖ ^ 2) ∧ ∀ j, ∑ i, χ' (j, i) = χ j :=
  ⟨fine T G ε, fine_pos T0 G0 e0, fun _ hP _ _ a _ s _ _ _ _ _ _ hG hU h =>
    finer_inside (E := fun B : Q →L[ℂ] Q => B) inside_self T0 G0 e0 hU (fun c _ => lift_box hP a s c) hG h⟩

variable [DecidableEq κ]

/-- **A closed universe in a state that never changes: in each history the matter has a state of its own.** The universe has a size, light with any number of waves, and matter with finitely many levels and any law `P` of its own that is continuous in time. Matter and light act on each other with the strength of real light, at most `G`. The state `Φ` of the universe never changes.

Fix a time `T` and an error `ε`. Then there is a number `N₀` such that the following holds if the waves are measured in units of at least `N₀` quanta. The state `Φ` is a mixture of finitely many histories `χ j` (`Owned`, up to `ε`). In the history `j` each wave has a phase and an amplitude and goes on at its frequency, the matter is in the state `q j` at the time zero, whatever the size and the light do, and matter and size obey Schrödinger's equation with the force of this classical wave. For every quantity of the matter, the histories together show what `Φ` shows. -/
theorem own_there (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ N₀ : ℕ, ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q), (∀ v, Continuous fun t => P t v) →
    ∀ (f : κ → ℝ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ (Field Unit Q)),
    (Evolves (law f (sizes P)) U fun _ => glow (does a) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∑ k ∈ s, ‖a k‖ ≤ G →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q), Owned f (sizes P) U (fun B => beside B) a N s Φ T ε χ w ρ q := by
  obtain ⟨ε₁, p1, fin⟩ := finer (κ := κ) (Q := Q) T0 G0 e0
  obtain ⟨N₀, all⟩ := Populated.moving (κ := κ) (W := Field Unit Q) T0 G0 p1
  refine ⟨N₀, fun P hP f U a N s Φ hU one rest big hG => ?_⟩
  obtain ⟨J, i, χ, w, ρ, h⟩ := all f (sizes P) U (does a) N s Φ hU one rest big ((Finset.sum_le_sum fun k _ => beside_norm (κ := Unit) (a k)).trans hG)
  obtain ⟨I, i', χ', q, own, -, -⟩ := fin P hP f U a N s Φ J χ w ρ hG hU h
  exact ⟨J × I, inferInstance, χ', _, _, q, own⟩

/-- **Light and matter in a box, in a state that never changes: in each history the matter has a state of its own.** The same as `own_there` without the size of the universe. In the history `j` the matter alone obeys Schrödinger's equation with the force of the classical wave, and it is in the state `q j` at the time zero. -/
theorem own_there_box (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ N₀ : ℕ, ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q), (∀ v, Continuous fun t => P t v) →
    ∀ (f : κ → ℝ) (U : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q) (a : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ Q),
    (Evolves (law f P) U fun _ => glow a N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∑ k ∈ s, ‖a k‖ ≤ G →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ Q) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q), Owned f P U (fun B => B) a N s Φ T ε χ w ρ q := by
  obtain ⟨ε₁, p1, fin⟩ := finer_box (κ := κ) (Q := Q) T0 G0 e0
  obtain ⟨N₀, all⟩ := Populated.moving (κ := κ) (W := Q) T0 G0 p1
  refine ⟨N₀, fun P hP f U a N s Φ hU one rest big hG => ?_⟩
  obtain ⟨J, i, χ, w, ρ, h⟩ := all f P U a N s Φ hU one rest big hG
  obtain ⟨I, i', χ', q, own, -, -⟩ := fin P hP f U a N s Φ J χ w ρ hG hU h
  exact ⟨J × I, inferInstance, χ', _, _, q, own⟩

end cases

#print axioms fine_pos
#print axioms fine_works
#print axioms turned_back
#print axioms lift_box
#print axioms lift_universe
#print axioms finer_inside
#print axioms finer
#print axioms finer_box
#print axioms own_there
#print axioms own_there_box
end Ownfiner
