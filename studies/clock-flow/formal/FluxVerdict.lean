import ClockFlow.FluxBarrier

/-! The triangle criterion is necessary and sufficient. In the
degenerate case the identity channel is already a realization. -/
noncomputable section
namespace ClockFlow.Flux
open Matrix
variable {I : Type*}

theorem distinct {A : Edge I} (h : Skew A) {i j k : I}
    (n : curl A i j k ≠ 0) : i ≠ j ∧ j ≠ k ∧ k ≠ i := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    apply n
    rw [curl,skew_diag h,h i k]
    ring
  · rintro rfl
    apply n
    rw [curl,skew_diag h,h i j]
    ring
  rintro rfl
  apply n
  rw [curl,skew_diag h,h k j]
  ring

def triple (i j k : I) (d : i ≠ j ∧ j ≠ k ∧ k ≠ i) : Three ↪ I :=
  ⟨![i,j,k], by
    obtain ⟨x,y,z⟩ := d
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp_all [Ne.symm x,Ne.symm y,Ne.symm z]⟩

variable [Fintype I]

theorem curl_read (A : Edge I) (h : Skew A) (e : Three ↪ I) :
    flux A (lift e P) (lift e Q) = Real.sqrt 3/9 * curl A (e 0) (e 1) (e 2) := by
  rw [lift_flux,base_flux (A := restrict e A) (fun i j => h (e i) (e j))]
  rfl

theorem current_zero [Nonempty I] {A : Edge I} (h : Skew A) :
    (∀ B C, Pair B C → flux A B C = 0) ↔ Flat A := by
  constructor
  · intro f i j k
    by_contra g
    let e := triple i j k (distinct h g)
    have t := f _ _ (lift_pair e base_pair)
    rw [curl_read A h e] at t
    exact mul_ne_zero (by positivity : Real.sqrt 3/9 ≠ 0) g t
  intro z B C b
  exact flat_silent h z b.1.herm b.2.1.herm b.2.2

theorem unique_mean {p : I → ℝ} {A : Edge I} {T : Response (Obs I)}
    (b : ∀ i, 0 ≤ p i) (sk : Skew A)
    (fit : ∀ B C, Pair B C → net (weight p) T B C = flux A B C)
    {i j k : I} (g : curl A i j k ≠ 0) : p i = (p i+p j+p k)/3 := by
  exact (agreement b sk (triple i j k (distinct sk g)) fit).resolve_right g

theorem matched_flat {p E : I → ℝ} {T : Response (Obs I)}
    (b : ∀ i, 0 ≤ p i)
    (fit : ∀ B C, Pair B C → net (weight p) T B C = flux (area p E) B C) :
    Flat (area p E) := by
  intro i j k
  by_contra g
  have u : curl (area p E) j k i ≠ 0 := by
    intro e; apply g; unfold curl at e ⊢; linarith
  have v : curl (area p E) k i j ≠ 0 := by
    intro e; apply g; unfold curl at e ⊢; linarith
  have x := unique_mean b (area_skew p E) fit g
  have y := unique_mean b (area_skew p E) fit u
  have z := unique_mean b (area_skew p E) fit v
  apply g
  rw [curl,area,area,area,show p j = p i by linarith,show p k = p i by linarith]
  ring

theorem identity_net (p : I → ℝ) {B C : Obs I} (h : Pair B C) :
    net (weight p) (observe LinearMap.id) B C = 0 := by
  have g := trace_mul_comm C B
  simp [net,observe,g,h.2.2]

theorem fixed_channel [Nonempty I] {p : I → ℝ} (b : ∀ i, 0 ≤ p i) (E : I → ℝ) :
    (∃ Φ : Obs I →ₗ[ℝ] Obs I, ∀ B C, Pair B C →
      net (weight p) (observe Φ) B C = flux (area p E) B C) ↔ Flat (area p E) := by
  constructor
  · rintro ⟨Φ,h⟩
    exact matched_flat b h
  intro z
  refine ⟨LinearMap.id,fun B C h => ?_⟩
  rw [identity_net p h,(current_zero (area_skew p E)).mpr z B C h]

end ClockFlow.Flux
