import ModularTime.CliffSmall

noncomputable section
namespace ModularTime.Clifford.Cosine
open Real Set Submodule
open scoped InnerProductSpace
variable {K : Type*} [Fintype K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ω a : K → ℝ} {R U : ℝ → Op H} {g : H}

theorem short_rank (b : ∀ t, Bit (R t)) (unit : ‖g‖=1) (d : Orbit R U g)
    (iso : ∀ t x y, ⟪U t x,U t y⟫_ℂ=⟪x,y⟫_ℂ) (h : Basic R ω a g)
    (f : Function.Injective ω) (p : ∀ k, 0<ω k) (q : ∀ k, a k≠0)
    (low : Fintype.card K ≤ 2) :
    Module.Finite ℂ (firstSpace (choose R) g) ∧
    Module.finrank ℂ (firstSpace (choose R) g) ≤ Fintype.card K := by
  classical
  choose A r using fun k => represent (choose R) (cosine f p q k)
  choose B s using fun k => represent (choose R) (sine f p q k)
  have pure : ∀ k, ∃ z : ℂ, B k g=z • A k g := by
    intro k
    by_cases u : ∀ i, i=k
    · exact singleton b d h u (r k) (s k)
    obtain ⟨j,v⟩ := not_forall.mp u
    have w : ∀ i, i=k ∨ i=j := by
      intro i
      by_contra z
      rw [not_or] at z
      have t := (Finset.card_le_univ ({i,j,k}:Finset K)).trans low
      simp [v,z.1,z.2] at t
    exact pair b unit d h iso p q (f.ne (Ne.symm v)) w (r k) (s k) (r j) (s j)
  let X := fun k => A k g
  let M := span ℂ (range X)
  have y : ∀ x ∈ range (axis (K:=K) true) ∪ range (axis false),
      ∃ P, Lift (choose R) (vec ω a) x P ∧ P g ∈ M := by
    rintro _ (⟨k,rfl⟩|⟨k,rfl⟩)
    · exact ⟨A k,r k,subset_span (mem_range_self (f:=X) _)⟩
    obtain ⟨z,m⟩ := pure k
    exact ⟨B k,s k,m.symm ▸ M.smul_mem z (subset_span (mem_range_self (f:=X) k))⟩
  have t : firstSpace (choose R) g ≤ M := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨P,u,v⟩ := lift_span y (generated (vec ω a i))
    change choose R i g ∈ M
    rwa [← u.eq (.label i) (reflection b) h (root_mem _ _ 0)]
  haveI : Module.Finite ℂ M := Module.Finite.span_of_finite _ (finite_range _)
  exact ⟨Module.Finite.of_injective (Submodule.inclusion t) (Submodule.inclusion_injective t),
    (Submodule.finrank_mono t).trans (finrank_range_le_card (R:=ℂ) X)⟩

/-- The simple stationary cutoff, including the one- and two-frequency
cases. No finite-dimensional restriction on the competing Hilbert space. -/
theorem sharp (b : ∀ t, Bit (R t)) (unit : ‖g‖=1) (d : Orbit R U g)
    (iso : ∀ t x y, ⟪U t x,U t y⟫_ℂ=⟪x,y⟫_ℂ)
    (f : Function.Injective ω) (p : ∀ k, 0<ω k) (q : ∀ k, a k≠0)
    (ok : ∀ l, List.length l ≤ max 3 (Fintype.card K+1) →
      ‖branch (choose R) g l‖^2 = record (data ω a) l)
    (l : List Label) : ‖branch (choose R) g l‖^2 = record (data ω a) l := by
  by_cases low : Fintype.card K ≤ 2
  · have y : data ω a = fun i j => ⟪vec ω a i,vec ω a j⟫_ℝ := by
      funext i j
      exact (read _ _ _ _).symm
    rw [y] at ok ⊢
    let C := fun i j => ⟪vec ω a i,vec ω a j⟫_ℝ
    have sym : ∀ i j, C i j=C j i := fun i j => real_inner_comm _ _
    have opp : ∀ i, ∃ j, choose R j= -choose R i ∧ ∀ t, C j t= -C i t := by
      intro i
      obtain ⟨j,t,r⟩ := other R ω a i
      exact ⟨j,t,by intro t; simp only [C,r,inner_neg_left]⟩
    have v : ∀ l, List.length l ≤ 0+3 → ‖branch (choose R) g l‖^2 = record C l :=
      fun l m => ok l (by omega)
    have h : Basic R ω a g := truncated (reflection b) sym opp v
    obtain ⟨fin,r⟩ := short_rank b unit d iso h f p q low
    exact certify (reflection b) unit sym opp (r.trans low) v l
  exact simple_cutoff b unit d f p q (n := Fintype.card K-2) (by omega)
    (by omega) (fun l m => ok l (by omega)) l

end ModularTime.Clifford.Cosine

