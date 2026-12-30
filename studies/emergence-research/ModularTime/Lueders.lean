import ModularTime.VacuumRecords

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

/-- The effect of a concrete sequence of answers, including failures. -/
inductive Outcome (S : Set A) : ℕ → A → Prop
  | nil : Outcome S 0 1
  | yes {n : ℕ} {a b : A} : a ∈ S → Outcome S n b → Outcome S (n+1) (a*b*a)
  | no {n : ℕ} {a b : A} : a ∈ S → Outcome S n b →
      Outcome S (n+1) ((1-a)*b*(1-a))

theorem Record.of_readings (h : Record S m a) (ℓ : A →+ ℂ)
    (observed : ∀ k ≤ m, ∀ b, Outcome S k b → ℓ b = 0) :
    ℓ a = 0 := by
  induction h generalizing ℓ with
  | nil => exact observed 0 le_rfl 1 .nil
  | @next n a b p _ ih =>
    have e : jb a b = b + a*b*a - (1-a)*b*(1-a) := by
      unfold jb
      noncomm_ring
    have z : ℓ b = 0 := ih ℓ (fun k l => observed k (Nat.le_succ_of_le l))
    have y : ℓ (a*b*a) = 0 :=
      ih (ℓ.comp ((AddMonoidHom.mulRight a).comp (AddMonoidHom.mulLeft a)))
        (fun k l _ w => observed _ (Nat.succ_le_succ l) _ (.yes p w))
    have d : ℓ ((1-a)*b*(1-a)) = 0 :=
      ih (ℓ.comp ((AddMonoidHom.mulRight (1-a)).comp (AddMonoidHom.mulLeft (1-a))))
        (fun k l _ w => observed _ (Nat.succ_le_succ l) _ (.no p w))
    rw [e,map_sub,map_add,z,y,d,add_zero,sub_zero]

/-- Identical classical Lüders probabilities through depth n force
equality of every ordered complex amplitude at the same depth or less. -/
theorem lueders {u : ℝ → A →+* A} {φ ψ : A →+ ℂ}
    (p : Vacuum u φ) (q : Vacuum u ψ)
    (z : ∀ a, u 0 a = a) (closed : ∀ t x, x ∈ S → u t x ∈ S)
    (data : ∀ k ≤ n, ∀ b, Outcome S k b → φ b = ψ b)
    (e : m ≤ n) (h : Word S m a) : φ a = ψ a := by
  apply tomography p q z closed _ e h
  intro k l x d
  apply sub_eq_zero.mp
  exact d.of_readings (φ-ψ) (fun j v y w => by
    rw [AddMonoidHom.sub_apply,data _ (v.trans l) y w,sub_self])
end ModularTime.Words
