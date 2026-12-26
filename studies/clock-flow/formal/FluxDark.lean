import ClockFlow.FluxVacancy

/-! A record with some nonzero calibration exists exactly when
all zero-weight energies coincide. No restriction if none are empty. -/
noncomputable section
namespace ClockFlow.Flux.Record
variable {I : Type*} [Fintype I] {p E : I → ℝ}

def SameEmpty (p E : I → ℝ) := ∀ i j, p i = 0 → p j = 0 → E i = E j

theorem nonzero_scale (r : ∀ i, 0 ≤ p i) (u : ∃ i, p i ≠ 0) :
    (∃ t : ℝ, 0 < t ∧ Feasible p (scale t (area p E))) ↔ SameEmpty p E := by
  obtain ⟨k,l⟩ := u
  constructor
  · rintro ⟨t,n,f⟩ i j x y
    exact forced_equal n.ne' f x y l
  intro h
  by_cases z : ∃ i, p i = 0
  · obtain ⟨i,a⟩ := z
    let B : Edge I := fun j m => curl (area p E) i j m
    have d (j : I) (b : p j = 0) (m : I) : B j m = 0 := by
      simp only [B,curl,area,a,b,h i j a b]
      ring
    obtain ⟨t,n,b⟩ := small r d
    refine ⟨t,n,(one_empty (scaled_skew (area_skew p E) t) a).mpr ?_⟩
    have e : (fun j m => curl (scale t (area p E)) i j m) = scale t B := by
      funext j m
      simp only [B,curl,scale]
      ring
    rw [e]
    exact b
  obtain ⟨t,n,b⟩ := small (B := area p E) r (fun i a => False.elim (z ⟨i,a⟩))
  refine ⟨t,n,fun _ => 0,?_⟩
  simpa [Budget,residual] using b

omit [Fintype I] in
theorem pure_empty (k : I) (q : ∀ i ≠ k, p i = 0) (h : SameEmpty p E) :
    Flat (area p E) := by
  intro i j m
  by_contra g
  obtain ⟨a,b,c⟩ := distinct (area_skew p E) g
  apply g
  by_cases s : i = k
  · subst i
    have x := q j a.symm
    have y := q m c
    simp [curl,area,x,y,h j m x y]
  by_cases t : j = k
  · subst j
    have x := q i s
    have y := q m b.symm
    simp [curl,area,x,y,h i m x y]
  have x := q i s
  have y := q j t
  simp [curl,area,x,y,h i j x y]

end ClockFlow.Flux.Record
