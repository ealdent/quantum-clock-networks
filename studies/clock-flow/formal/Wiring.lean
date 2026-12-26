import ClockFlow.Capacity

/-! Connect the grounded rule directly to the hidden-mode obstruction.
A zero bare link would give a two-dimensional passive subspace. -/
noncomputable section
namespace ClockFlow
open Module
variable {P : Type*} [Fintype P] {c h : ℂ} {l : List P} {A L : Matrix P P ℂ}

def loadMap (A : Matrix P P ℂ) : (Option P → ℂ) →ₗ[ℂ] (Option P → ℂ) where
  toFun := load A
  map_add' x y := by
    have add : ∀ i, current A ((x+y) none) (fun j => (x+y) (some j)) i =
        current A (x none) (fun j => x (some j)) i +
        current A (y none) (fun j => y (some j)) i := by
      intro i
      simp only [current, act, Pi.add_apply, add_sub_add_comm, smul_add, Finset.sum_add_distrib]
    simp only [Pi.add_apply] at add
    funext i
    cases i <;> simp only [load, Pi.add_apply, add, Finset.sum_add_distrib, neg_add]
  map_smul' a x := by
    have mul : ∀ i, current A ((a • x) none) (fun j => (a • x) (some j)) i =
        a • current A (x none) (fun j => x (some j)) i := by
      intro i
      simp only [current, act, Pi.smul_apply, ← smul_sub, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    simp only [Pi.smul_apply] at mul
    funext i
    cases i <;> simp only [load, Pi.smul_apply, RingHom.id_apply, mul, Finset.smul_sum, smul_neg]

theorem Line.hidden_cost [DecidableEq P] {M : Type*} [Fintype M]
    (line : Line (center (solo L) h) c l)
    (ha : A * L = 1) (hl : L * A = 1)
    (herm : L.IsHermitian) (hh : star h = h) (hc : star c = -c) (hn : c ≠ 0)
    (B : (Option P → ℂ) →ₗ[ℂ] (M → ℂ))
    (pass : ∀ y, B y = 0 → ∀ i, Passive (y i) (load A y i)) :
    Fintype.card P ≤ Fintype.card M := by
  have e := hidden (loadMap A) B pass line.covers_all (calib_real herm hh) hc hn
    (line.all_loads ha hl hn)
  simpa [Fintype.card_option] using e

section Dense
variable {Q : Type*} [DecidableEq Q] {D : Q → ℂ} {r : Q} {s : List Q}

def spike (i : Q) : Q → ℂ := Pi.single i 1

def couple (i j : Q) : (ℂ × ℂ) →ₗ[ℂ] (Q → ℂ) where
  toFun p := p.1 • spike i + p.2 • spike j
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' a p := by simp [smul_add, mul_smul]

theorem couple_injective {i j : Q} (ne : i ≠ j) : Function.Injective (couple i j) := by
  intro p q e
  ext
  all_goals
    have a := congrFun e i
    have b := congrFun e j
    simp [couple, spike, ne, ne.symm] at a b
    simp [a,b]

/-- Input pair uses the standard coordinate vectors. The diagonal must be
real and the alleged zero link must vanish in both directions. -/
theorem dense (w : (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) (cov : ∀ j, j ∈ r :: s)
    (hd : ∀ j, star (D j) = D j) (hc : star c = -c) (hn : c ≠ 0)
    (route : ∀ y, Around c D y (w y) (r :: s))
    (realDiag : ∀ i, star (w (spike i) i) = w (spike i) i)
    {i j : Q} (ne : i ≠ j) (ij : w (spike j) i = 0) (ji : w (spike i) j = 0) : False := by
  unfold spike at ij ji
  let e := couple i j
  have hp : ∀ p k, Passive (e p k) (w.comp e p k) := by
    intro p k
    change Passive ((p.1 • spike i + p.2 • spike j) k)
      (w (p.1 • spike i + p.2 • spike j) k)
    rw [map_add, map_smul, map_smul]
    by_cases a : k = i
    · subst k
      right
      exact ⟨_, realDiag i, by simp [ij,spike, ne, mul_comm]⟩
    by_cases b : k = j
    · subst k
      right
      exact ⟨_, realDiag j, by simp [ji,spike, ne.symm, mul_comm]⟩
    left
    simp [spike, a, b]
  have b := simple e (w.comp e) (couple_injective ne) hp cov hd hc hn (fun y => route (e y))
  simp [finrank_prod] at b

end Dense
end ClockFlow
