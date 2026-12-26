import ClockFlow.BranchStats

/-! The first column of a unitary over a matrix algebra is an
instrument. Every setting of any causal strategy uses the very same
local schedule, with bounded aggregate error at every finite cut. -/
noncomputable section
namespace ClockFlow.Control
open Set Filter Topology
variable {G ζ : Type*} {ι : ℕ → Type*} {n : ℕ}
    {A B : ∀ n, ι n → G → ζ → G} {L : ℕ → ℕ → Set (G → ζ → G)}
    {δ : ℕ → ℝ} {F : Set G} {x : G} {a : ℕ → ℕ}
variable [Fintype ζ] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {g : Graph G E} {Λ ε : ℝ}

omit [NormedSpace ℂ G] in
theorem column {J : Type*} [MetricSpace J] {U : J → J} {S : Set (J → J)}
    (embed : G → J) (project : ζ → J → G) (con : ∀ z x y, dist (project z x) (project z y) ≤ dist x y)
    {T : Set (G → ζ → G)} (cover : ∀ u ∈ S, (fun x z => project z (u (embed x))) ∈ T)
    (a : Approx S U) : Approx T (fun x z => project z (U (embed x))) := by
  intro F j ε e
  obtain ⟨u,v,w⟩ := a _ (j.image embed) _ e
  refine ⟨_,cover u v,fun x hx => (dist_pi_lt_iff e).mpr fun z => ?_⟩
  exact (con z _ _).trans_lt (w _ ⟨x,hx,rfl⟩)

def Normalized (g : Graph G E) (f : G → ζ → G) :=
    ∀ y, (∑ z, ‖g.put (f y z)‖^2) = ‖g.put y‖^2

theorem register [Nonempty ζ] [∀ n, Finite (ι n)]
    (b : Band g Λ) (h : ∀ a n i, Approx (late L a) (A n i))
    (k : ∀ n i, Instrument b (A n i)) (j : F.Finite) (e : 0 < ε) (a₀ : ℕ)
    (ideal : ∀ n i, Normalized g (A n i))
    (phys : ∀ a c, ∀ f ∈ L a c, Normalized g f)
    (unit : ∀ x ∈ F, ‖g.put x‖=1)
    (low : ∀ p x, x ∈ F → ∀ n d,
      ‖g.rate (walk A p x n d)‖ ≤ Λ*‖g.put (walk A p x n d)‖) :
    ∃ a B, a 0=a₀ ∧ TreePlan L A B (allowance ζ ε) F a ∧ Success b A B F ε ∧
      ∀ p x, x ∈ F → ∀ n,
        TV g (walk B p x n) (walk A p x n) < ε ∧
        total (fun d => ‖g.rate (walk B p x n d)‖) < Λ+(1+Λ)*ε := by
  obtain ⟨a,B,o,m,t⟩ := instruments b h k j e a₀
  refine ⟨a,B,o,m,t,fun p x hx n => ?_⟩
  have r := (probability g (B := A) ideal p x n).trans (unit x hx)
  have v := (probability g (B := B) (fun n i => phys _ _ _ (m.2.1 n i)) p x n).trans
    (unit x hx)
  have w := t p x hx n
  refine ⟨(variation b _ _ v r).trans_lt w,?_⟩
  have l := total_mono (f := fun d => ‖g.rate (walk A p x n d)‖)
    (fun _ => norm_nonneg _) (low p x hx n)
  rw [total_mul b.bound,r,mul_one] at l
  exact (energy b _ _ l).trans_lt
    (by have z := mul_lt_mul_of_pos_left w (by linarith [b.bound] : 0 < 1+Λ)
        exact add_lt_add_left z _)

end ClockFlow.Control
