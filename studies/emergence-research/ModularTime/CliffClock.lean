import ModularTime.CliffIsolate

noncomputable section
namespace ModularTime.Clifford.Cosine
open Real Set Submodule
open scoped InnerProductSpace
variable {K : Type*} [Fintype K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ω a : K → ℝ} {R U : ℝ → Op H} {g : H}

theorem generated [DecidableEq K] (x : Space K) :
    x ∈ span ℝ (range (axis (K:=K) true) ∪ range (axis false)) := by
  have b : x = ∑ p : K × Bool, x p • axis p.2 p.1 := by
    apply PiLp.ext
    intro i
    let e := PiLp.projₗ (𝕜:=ℝ) 2 (fun _ : K × Bool => ℝ) i
    change x i = e (∑ p : K × Bool, x p • axis p.2 p.1)
    rw [map_sum]
    simp [e,axis,EuclideanSpace.single_apply]
  rw [b]
  apply Submodule.sum_mem
  rintro ⟨k,_|_⟩ _
  · exact smul_mem _ _ (subset_span (Or.inr (mem_range_self _)))
  · exact smul_mem _ _ (subset_span (Or.inl (mem_range_self _)))

theorem full [DecidableEq K] (f : Function.Injective ω) (p : ∀ k, 0<ω k)
    (q : ∀ k, a k≠0) :
    Decomposition (vec ω a) (flow ω) (axis true) (axis false)
      (fun k t => cos (ω k*t)) (fun k t => sin (ω k*t)) :=
  ⟨plane ω,cosine f p q,sine f p q,fun _ => generated _⟩

def choose (R : ℝ → Op H) (i : Label) := if i.2 then R i.1 else -R i.1

theorem reflection (b : ∀ t, Bit (R t)) (i : Label) : Bit (choose R i) := by
  unfold choose
  split
  · exact b _
  exact (b _).neg

omit [Fintype K] in
theorem other (R : ℝ → Op H) (ω a : K → ℝ) (i : Label) :
    ∃ j, choose R j= -choose R i ∧ vec ω a j= -vec ω a i := by
  obtain ⟨t,b⟩ := i
  exact ⟨(t,!b),by cases b <;> simp [choose],negative ω a t b⟩

structure Orbit (R U : ℝ → Op H) (g : H) : Prop where
  action : ∀ s t x, U s (R t x)=R (s+t) (U s x)
  fixed : ∀ s, U s g=g
  simple : ∀ x, (∀ s, U s x=x) → ∃ z : ℂ, z • g=x

theorem Orbit.covariant (b : Orbit R U g) (ω a : K → ℝ) :
    Stationary (choose R) (vec ω a) g U (flow ω) where
  labels t i := by
    refine ⟨(t+i.1,i.2),shifted _ _ _ _,?_⟩
    obtain ⟨s,l⟩ := i
    cases l <;> simp [choose,b.action]
  fixed := b.fixed
  simple := b.simple

/-- Actual signed cosine transition formula. For k≥3 distinct positive
frequencies this is depth k+1. No generator or dimension bound on H.
The real amplitudes a give masses a². Signs are part of the observed labels. -/
theorem simple_cutoff (b : ∀ t, Bit (R t)) (unit : ‖g‖=1) (d : Orbit R U g)
    (f : Function.Injective ω) (p : ∀ k, 0<ω k) (q : ∀ k, a k≠0)
    {n : ℕ} (lo : 1 ≤ n) (size : Fintype.card K ≤ n+2)
    (ok : ∀ l, List.length l ≤ n+3 → ‖branch (choose R) g l‖^2 = record (data ω a) l)
    (l : List Label) : ‖branch (choose R) g l‖^2 = record (data ω a) l := by
  classical
  have y : data ω a = fun i j => ⟪vec ω a i,vec ω a j⟫_ℝ := by
    funext i j
    exact (read _ _ _ _).symm
  rw [y] at ok ⊢
  exact stationary_cutoff (d.covariant ω a) (reflection b) unit (other _ _ _)
    (full f p q) lo size ok l

end ModularTime.Clifford.Cosine

