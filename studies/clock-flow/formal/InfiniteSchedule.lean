import ClockFlow.BandError

/-! No finite time horizon and no limit on how many classical settings
can be offered overall. Only finitely many at each stage. -/
noncomputable section
namespace ClockFlow.Control
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {ι : ℕ → Type*} [∀ n, Finite (ι n)]
    {A B : ∀ n, ι n → G → G} {L : ℕ → ℕ → Set (G → G)}
    {δ : ℕ → ℝ} {F : Set G} {x : G}
variable {g : Graph G E} {Λ : ℝ} {a : ℕ → ℕ}

def share (ε : ℝ) (n : ℕ) := ε/2*(1/2:ℝ)^n

theorem budget {ε : ℝ} (e : 0 < ε) (n : ℕ) :
    ∑ i ∈ Finset.range n, share ε i < ε := by
  unfold share
  rw [← Finset.mul_sum]
  have k := geom_sum_mul (1/2:ℝ) n
  nlinarith [show 0 < ε*(1/2:ℝ)^n by positivity,congrArg (ε * ·) k]

def Faithful (g : Graph G E) (Λ : ℝ) (A B : ∀ n, ι n → G → G)
    (F : Set G) (ε : ℝ) :=
  ∀ (p : ∀ n, ι n) x, x ∈ F → ∀ n,
    dist (g.put (run B p x n)) (g.put (run A p x n)) < ε ∧
    ‖g.rate (run B p x n)-g.rate (run A p x n)‖ < (1+Λ)*ε

theorem compile (b : Band g Λ) (h : ∀ a n i, Approx (tail L a) (A n i))
    (k : ∀ n i, b.Safe (A n i)) (j : F.Finite) {ε : ℝ} (e : 0 < ε) (a₀ : ℕ) :
    ∃ a B, a 0=a₀ ∧ Plan L A B (share ε) F a ∧ Faithful g Λ A B F ε := by
  obtain ⟨a,B,z,m⟩ := schedule h j (δ := share ε)
    (fun _ => by unfold share; positivity) a₀
  refine ⟨a,B,z,m,fun p x hx n => ?_⟩
  have u := (b.track m k p hx n).trans_lt (budget e _)
  exact ⟨(b.state _ _).trans_lt u,(b.strong _ _).trans_lt
    (mul_lt_mul_of_pos_left u (by linarith [b.bound]))⟩

end ClockFlow.Control
