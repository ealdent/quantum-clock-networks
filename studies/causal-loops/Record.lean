import Init

/-!
# Redundant records of an isolated clock

This file formalizes the finite algebra after splitting a stationary
eigenvector into equally weighted conditional branches. Each branch w t is
normalized. A reader's test at t fixes that branch and kills every other.
The clock and the rest are assumed to have additive generators.

No Hilbert-space library is needed. The laws used for the pairing are listed
explicitly. The existence of perfect tests from orthogonal reduced supports,
the Fourier-clock equal weights, and the spectral interpretation of the final
test identity are separate analytic steps.
-/

namespace ClockRecord

def sumTo {X : Type} [Zero X] [Add X] (f : Nat → X) : Nat → X
  | 0 => 0
  | k + 1 => sumTo f k + f k

variable {V K O : Type} [Zero V] [Add V] [Zero K] [One K] [Add K] [Mul K]

/-- Basic laws for the inner product, linear in the second argument.
V represents the world vectors and K the scalars. -/
structure Geometry (V K : Type) [Zero V] [Add V] [Zero K] [One K] [Add K] [Mul K] where
  dot : V → V → K
  scale : K → V → V
  dot_zero : ∀ u, dot u 0 = 0
  dot_add : ∀ u v w, dot u (v + w) = dot u v + dot u w
  dot_scale : ∀ u c v, dot u (scale c v) = c * dot u v
  add_zero : ∀ a : K, a + 0 = a
  zero_add : ∀ a : K, 0 + a = a
  mul_one : ∀ a : K, a * 1 = a
  mul_zero : ∀ a : K, a * 0 = 0

/-- O indexes separate readers. The test corresponding to a tick is local to
the reader. We only use its self-adjointness and action on the branches. -/
structure Records (g : Geometry V K) (O : Type) (n : Nat) where
  reader : O
  w : Nat → V
  test : O → Nat → V → V
  unit : ∀ t, t < n → g.dot (w t) (w t) = 1
  adjoint : ∀ o t u v, g.dot (test o t u) v = g.dot u (test o t v)
  keep : ∀ o t, t < n → test o t (w t) = w t
  kill : ∀ o t s, t < n → s < n → t ≠ s → test o t (w s) = 0

variable {g : Geometry V K} {n : Nat} (r : Records g O n)

/-- A term that bypasses one reader commutes with that reader's tests. -/
def Bypasses (L : V → V) : Prop :=
  ∃ o, ∀ t v, r.test o t (L v) = L (r.test o t v)

/-- A surviving perfect copy of the label prevents that term from
connecting two different branches. -/
theorem bypass_entry_zero (L : V → V) (locality : Bypasses r L)
    (lin : L 0 = 0) {t s : Nat} (ht : t < n) (hs : s < n) (ne : t ≠ s) :
    g.dot (r.w t) (L (r.w s)) = 0 := by
  obtain ⟨o, comm⟩ := locality
  calc
    _ = g.dot (r.test o t (r.w t)) (L (r.w s)) := by rw [r.keep o t ht]
    _ = g.dot (r.w t) (r.test o t (L (r.w s))) := r.adjoint o t _ _
    _ = 0 := by rw [comm, r.kill o t s ht hs ne, lin, g.dot_zero]

theorem orthogonal {t s : Nat} (ht : t < n) (hs : s < n) (ne : t ≠ s) :
    g.dot (r.w t) (r.w s) = 0 :=
  bypass_entry_zero r id ⟨r.reader, fun _ _ => rfl⟩ rfl ht hs ne

private theorem local_sum_zero (L : Nat → V → V) (m : Nat)
    (locality : ∀ i, i < m → Bypasses r (L i))
    (lin : ∀ i, i < m → L i 0 = 0)
    {t s : Nat} (ht : t < n) (hs : s < n) (ne : t ≠ s) :
    g.dot (r.w t) (sumTo (fun i => L i (r.w s)) m) = 0 := by
  induction m with
  | zero => exact g.dot_zero _
  | succ m ih =>
    rw [sumTo, g.dot_add,
      ih (fun i hi => locality i (by omega)) (fun i hi => lin i (by omega)),
      bypass_entry_zero r (L m) (locality m (by omega)) (lin m (by omega)) ht hs ne,
      g.add_zero]

/-- Project the clock action onto branch t. -/
theorem project_clock (a : Nat → K) {t : Nat} (ht : t < n) :
    g.dot (r.w t) (sumTo (fun u => g.scale (a u) (r.w u)) n) = a t := by
  have aux (k) (hk : k ≤ n) :
      g.dot (r.w t) (sumTo (fun u => g.scale (a u) (r.w u)) k) =
        (if t < k then a t else 0) := by
    induction k with
    | zero => simp [sumTo, g.dot_zero]
    | succ k ih =>
      rw [sumTo, g.dot_add, g.dot_scale, ih (by omega)]
      by_cases eq : t = k
      · subst k
        rw [r.unit _ ht, g.mul_one, if_neg (by omega), if_pos (by omega), g.zero_add]
      · rw [orthogonal r ht (by omega) eq, g.mul_zero, g.add_zero]
        by_cases h : t < k
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
  simpa [ht] using aux n (Nat.le_refl _)

/-- In row s of the clock basis the eigenvalue equation is the sum of
the clock component, the world terms L, and the residual term D. -/
def Stationary (h : Nat → Nat → K) (L : Nat → V → V) (m : Nat)
    (D : V → V) (E : K) : Prop :=
  ∀ s, s < n →
    sumTo (fun u => g.scale (h s u) (r.w u)) n +
      sumTo (fun i => L i (r.w s)) m + D (r.w s) = g.scale E (r.w s)

/-- Exactly the transposed off-diagonal entry must be supplied by D. -/
theorem compressed_balance {h : Nat → Nat → K} {L : Nat → V → V} {m : Nat}
    {D : V → V} {E : K} (eig : Stationary r h L m D E)
    (locality : ∀ i, i < m → Bypasses r (L i))
    (lin : ∀ i, i < m → L i 0 = 0)
    {t s : Nat} (ht : t < n) (hs : s < n) (ne : t ≠ s) :
    h s t + g.dot (r.w t) (D (r.w s)) = 0 := by
  have e := congrArg (g.dot (r.w t)) (eig s hs)
  rw [g.dot_add, g.dot_add, project_clock r (h s) ht,
    local_sum_zero r L m locality lin ht hs ne, g.add_zero, g.dot_scale,
    orthogonal r ht hs ne, g.mul_zero] at e
  exact e

/-- Without a term touching all readers the clock is diagonal in the
recorded basis. This rules out any nonzero off-diagonal clock entry. -/
theorem no_tick {h : Nat → Nat → K} {L : Nat → V → V} {m : Nat} {E : K}
    (eig : Stationary r h L m (fun _ => 0) E)
    (locality : ∀ i, i < m → Bypasses r (L i))
    (lin : ∀ i, i < m → L i 0 = 0)
    {t s : Nat} (ht : t < n) (hs : s < n) (ne : t ≠ s) : h s t = 0 := by
  have e := compressed_balance r eig locality lin ht hs ne
  rw [g.dot_zero, g.add_zero] at e
  exact e

/-- Two additive tests that give equal values on diagonal matrices must
give complementary values on the clock transpose and the compressed D.
For Fourier extremal energy kets the tests are Rayleigh expectations. -/
theorem equal_diagonal_tests {h : Nat → Nat → K} {L : Nat → V → V} {m : Nat}
    {D : V → V} {E : K} (eig : Stationary r h L m D E)
    (locality : ∀ i, i < m → Bypasses r (L i))
    (lin : ∀ i, i < m → L i 0 = 0)
    {R : Type} [Add R] (f₁ f₂ : (Nat → Nat → K) → R)
    (add₁ : ∀ x y, f₁ (fun i j => x i j + y i j) = f₁ x + f₁ y)
    (add₂ : ∀ x y, f₂ (fun i j => x i j + y i j) = f₂ x + f₂ y)
    (agree : ∀ z, (∀ i j, i < n → j < n → i ≠ j → z i j = 0) → f₁ z = f₂ z) :
    f₁ (fun i j => h j i) + f₁ (fun i j => g.dot (r.w i) (D (r.w j))) =
    f₂ (fun i j => h j i) + f₂ (fun i j => g.dot (r.w i) (D (r.w j))) := by
  rw [← add₁, ← add₂]
  exact agree _ (fun _ _ hi hj ne => compressed_balance r eig locality lin hi hj ne)

end ClockRecord
