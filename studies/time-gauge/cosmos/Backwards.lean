import Smallwindow

/- **A history followed back from its start.**

**What is proved.**
1. `motion_turn`: a history with the lapse `N` is, with its momentum turned around, a history with the lapse `-N`. So the history before a start is the history after the start with the opposite momentum, run backward.
2. `Alive` says what it means that a start tells time in the direction `κ`, with `κ = 1` or `κ = -1`. For `κ = 1` this is `Allthrough.Lives` (`alive_forward`). For `κ = -1` what the state says through the packets obeys Schrödinger's equation with the opposite energy of the content, as it must for a history that is followed backward.

**What this does not show.** That nearly all starts are of this kind is shown in `Anydirection`. Here only the words and the turning are given. -/
namespace Backwards
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Manystarts Manytones Familypackets Mostof Mostgood Mostgravity Everyfield Wholeway Fieldhistories
open Fieldway hiding follow
open Allthrough hiding all_way every_state


variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ### Turning a history around -/

/-- The lapse `N` with the sign `κ`. For `κ = -1` a history is followed backward. -/
def way (κ : ℝ) (N : (Fin (n + 1) → ℝ) → ℝ) : (Fin (n + 1) → ℝ) → ℝ := fun q => κ * N q

theorem way_smooth (κ : ℝ) {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sN : ContDiff ℝ m N) : ContDiff ℝ m (way κ N) := contDiff_const.mul sN

theorem square {κ : ℝ} (sign : κ = 1 ∨ κ = -1) : κ * κ = 1 := by rcases sign with h | h <;> rw [h] <;> norm_num

theorem twice_turn {κ : ℝ} (sign : κ = 1 ∨ κ = -1) (p : Fin (n + 1) → ℝ) : κ • κ • p = p := by rw [smul_smul, square sign, one_smul]

theorem twice_way {κ : ℝ} (sign : κ = 1 ∨ κ = -1) (N : (Fin (n + 1) → ℝ) → ℝ) : way κ (way κ N) = N := funext fun q => by
  rw [way, way, ← mul_assoc, square sign, one_mul]

theorem norm_turn {κ : ℝ} (sign : κ = 1 ∨ κ = -1) (p : Fin (n + 1) → ℝ) : ‖κ • p‖ = ‖p‖ := by
  rcases sign with h | h <;> simp [h]

/-- With the sign `κ` in the lapse and in the momentum the speed is the same. -/
theorem speed_turn {κ : ℝ} (sign : κ = 1 ∨ κ = -1) (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (N : (Fin (n + 1) → ℝ) → ℝ) (p q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : speed (timed V E (way κ N)) (κ • p) q i = speed (timed V E N) p q i := by
  have a : ∀ (N : (Fin (n + 1) → ℝ) → ℝ) p, speed (timed V E N) p q i = N q * speed (law V E) p q i := fun N p => by
    rw [← speed_times]; simp [speed, timed, total]
  have b : speed (law V E) (κ • p) q i = κ * speed (law V E) p q i := by
    show ∑ j, metric q i j * (κ * p j) + 0 = κ * (∑ j, metric q i j * p j + 0)
    rw [add_zero, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [a, a, b, way, show κ * N q * (κ * speed (law V E) p q i) = κ * κ * (N q * speed (law V E) p q i) by ring, square sign, one_mul]

/-- And Hamilton's function has the sign `κ`. -/
theorem ham_turn {κ : ℝ} (sign : κ = 1 ∨ κ = -1) (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (N : (Fin (n + 1) → ℝ) → ℝ) (p : Fin (n + 1) → ℝ) : ham (timed V E (way κ N)) (κ • p) = fun q => κ * ham (timed V E N) p q := funext fun q => by
  have s : ∀ i, (κ • p) i ^ 2 = p i ^ 2 := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, sq κ, square sign, one_mul]
  simp only [timed, ham_total, Fintype.sum_unique, law_ham, s, way]
  ring

/-- **A history turned around.** If `q`, `p` is a history with the lapse `N`, then `q`, `κ p` is one with the lapse `κ N`, for `κ = 1` and for `κ = -1`. -/
theorem motion_turn {κ : ℝ} (sign : κ = 1 ∨ κ = -1) {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {T : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E N) T q p) : Motion (timed V E (way κ N)) T q fun s => κ • p s := by
  refine ⟨fun s hs i => (y.goes s hs i).congr_deriv (speed_turn sign V E N _ _ i).symm, fun s hs i => ((y.pushed s hs i).const_mul κ).congr_deriv ?_⟩
  have h : hill (fun q => κ * ham (timed V E N) (p s) q) (q s) i = κ * hill (ham (timed V E N) (p s)) (q s) i := by
    rcases sign with h | h
    · simp [hill, h]
    · have e := congrArg (fun l => l (along i)) (fderiv_neg (𝕜 := ℝ) (f := ham (timed V E N) (p s)) (x := q s))
      have f : (fun q => κ * ham (timed V E N) (p s) q) = -ham (timed V E N) (p s) := funext fun q => by rw [h, neg_one_mul]; rfl
      rw [hill, f, h, neg_one_mul]
      exact e
  rw [ham_turn sign, h]
  ring

/-- The same in the other direction. -/
theorem motion_back {κ : ℝ} (sign : κ = 1 ∨ κ = -1) {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {T : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E (way κ N)) T q p) : Motion (timed V E N) T q fun s => κ • p s := by
  have h := motion_turn sign y
  rwa [twice_way sign] at h

/-- A start with the opposite momentum is a start of the same kind. -/
theorem turn_starts {κ : ℝ} (sign : κ = 1 ∨ κ = -1) {V : (Fin (n + 1) → ℝ) → ℝ} {α β r ρ δ : ℝ} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hz : z ∈ starts V α β r ρ δ) : (z.1, κ • z.2) ∈ starts V α β r ρ δ := by
  have s : ∀ i, (κ • z.2) i ^ 2 = z.2 i ^ 2 := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, sq κ, square sign, one_mul]
  refine ⟨hz.1, ?_, ?_⟩
  · simp only [s]; exact hz.2.1
  · simp only [s]; exact hz.2.2

/-! ### The starts that tell time all the way -/

/-- **A start that tells time all the way in the direction `κ`.** As `Allthrough.Throughout`, for the lapse `κ N`. The history `q'`, `p'` begins at the place of the start with the momentum `κ z.2`, and it has the lapse `N`. For `κ = -1` it is the history before the start, run backward. -/
def Through (κ : ℝ) (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (N : (Fin (n + 1) → ℝ) → ℝ) (α β α₁ β₁ t₀ : ℝ) (k₀ : Set (Fin (n + 1) → ℝ)) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) (δ τ R η : ℝ)
    (q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : Prop :=
  ∃ t q' p', Motion (timed V E N) t q' p' ∧ q' 0 = z.1 ∧ p' 0 = κ • z.2 ∧ (∀ s ∈ Icc 0 t, q' s 0 ∈ Icc α₁ β₁) ∧ (q' t 0 = α₁ ∧ 0 < p' t 0 ∨ q' t 0 = β₁ ∧ p' t 0 < 0) ∧ t₀ ≤ t ∧
    ∃ j : ℕ, j * τ ≤ t ∧ t < (j + 1) * τ ∧ Tells V E (way κ N) α β k₀ M₀ δ (j * τ) R η (q j) (p j) (M j) (c j) (A j) K Ψ z ∧ ∀ s ∈ Icc 0 (j * τ), q j z s = q' s

/-- **A start that tells the time of clocks at rest all the way in the direction `κ`.** As `Allthrough.Lives`, for the lapse `κ exp (-3 a)`. For `κ = -1` what the state says obeys Schrödinger's equation with the energy `-h a`: the history is followed backward. -/
def Alive (κ : ℝ) (V : (Fin (n + 1) → ℝ) → ℝ) (h : ℝ → W →L[ℂ] W) (α₁ β₁ t₀ : ℝ) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) (δ τ R η : ℝ) (q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : Prop :=
  |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ ∧
  ∃ t q' p', Motion (timed V (content h) proper) t q' p' ∧ q' 0 = z.1 ∧ p' 0 = κ • z.2 ∧ (∀ s ∈ Icc 0 t, q' s 0 ∈ Icc α₁ β₁) ∧ (q' t 0 = α₁ ∧ 0 < p' t 0 ∨ q' t 0 = β₁ ∧ p' t 0 < 0) ∧ t₀ ≤ t ∧
    ∃ j : ℕ, j * τ ≤ t ∧ t < (j + 1) * τ ∧ (∀ s ∈ Icc 0 (j * τ), q j z s = q' s) ∧ Motion (timed V (content h) (way κ proper)) (j * τ) (q j z) (p j z) ∧ p j z 0 = z.2 ∧ Goes (timed V (content h) (way κ proper)) (j * τ) (q j z) (p j z) (M j z) (c j z) (A j z) ∧ M j z 0 = M₀ ∧ c j z 0 = 1 ∧ A j z 0 = 0 ∧
      Schrodinger (fun s => κ • h (q j z s 0)) (j * τ) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ z)

section starts
variable {κ : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {h : ℝ → W →L[ℂ] W} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {α β α₁ β₁ t₀ : ℝ} {k₀ : Set (Fin (n + 1) → ℝ)} {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {δ τ R η : ℝ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → W} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}

theorem alive (t : Through κ V (content h) proper α β α₁ β₁ t₀ k₀ M₀ δ τ R η q p M c A K Ψ z) : Alive κ V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ z := by
  obtain ⟨t, q', p', y, q0, p0, stays, leaves, long, j, le, lt, tells, same⟩ := t
  have time := tells.time
  have e : ∀ q : Fin (n + 1) → ℝ, way κ proper q • content h q = κ • h (q 0) := fun q => by rw [way, mul_smul, proper_content]
  simp only [e] at time
  exact ⟨tells.rule, t, q', p', y, q0, p0, stays, leaves, long, j, le, lt, same, tells.history, tells.start.2, tells.packet, tells.shape.1, tells.shape.2.1, tells.shape.2.2, time⟩

theorem through_place (t : Through κ V E N α β α₁ β₁ t₀ k₀ M₀ δ τ R η q p M c A K Ψ z) : z.1 ∈ k₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, tells, _⟩ := t
  exact tells.place

/-- The shortest time can be made smaller. -/
theorem Alive.less {t₁ : ℝ} (le : t₁ ≤ t₀) (l : Alive κ V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ z) : Alive κ V h α₁ β₁ t₁ M₀ δ τ R η q p M c A K Ψ z := by
  obtain ⟨rule, t, q', p', y, q0, p0, stays, leaves, long, rest⟩ := l
  exact ⟨rule, t, q', p', y, q0, p0, stays, leaves, le.trans long, rest⟩

/-- **Forward this is what is known**: for `κ = 1` a start of this kind is one of `Allthrough.Lives`. -/
theorem alive_forward : Alive 1 V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ z ↔ Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ z := by
  have e : way 1 (proper (n := n)) = proper := funext fun q => one_mul _
  simp only [Alive, Lives, e, one_smul]

end starts

#print axioms way_smooth
#print axioms square
#print axioms twice_turn
#print axioms twice_way
#print axioms norm_turn
#print axioms speed_turn
#print axioms ham_turn
#print axioms motion_turn
#print axioms motion_back
#print axioms turn_starts
#print axioms alive
#print axioms through_place
#print axioms Alive.less
#print axioms alive_forward
end Backwards
