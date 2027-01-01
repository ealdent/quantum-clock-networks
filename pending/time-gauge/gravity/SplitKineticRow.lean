import SplitKineticRowSpan
import SplitAllCellLift

/-! # Vacuum factorization and uniform moments of the site kinetic variables -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM
open Grid (gram)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential

variable {n : ℕ}

private theorem local_K (x : Site n) :
    K n x ∈ wickSpan (Peak.F n) (fun a => a.1 = x) :=
  block_mem _ _ ((Peak.kinetic_support n x).mono fun _ h => h.2)

private theorem outside_K {x y : Site n} (hne : y ≠ x) :
    K n y ∈ wickSpan (Peak.F n) (fun a => a.1 ≠ x) := by
  refine block_mem _ _ ((Peak.kinetic_support n y).mono ?_)
  intro l h a ha
  rw [h.2 a ha]
  exact hne

private theorem vacuum_unit (n : ℕ) :
    Cloud.test (1 : Grid.Poly (Site n) Slot) 1 1 = 1 := by
  simp [Cloud.test_apply,Grid.gram_unit]

/-- Every polynomial supported on one site commutes and has a factored
vacuum expectation with every polynomial supported on its complement. -/
theorem site_factor (x : Site n) {U Y : Grid.Op (Site n) Slot}
    (hu : U ∈ wickSpan (Peak.F n) (fun a => a.1 = x))
    (hy : Y ∈ wickSpan (Peak.F n) (fun a => a.1 ≠ x)) :
    U * Y = Y * U ∧ Cloud.test 1 1 (U * Y) = Cloud.test 1 1 U * Cloud.test 1 1 Y := by
  refine wickSpan_factor _ (vacuum_unit n) (fun a l => Cloud.vacuum_nonempty a l) ?_ hu hy
  intro a b ha hb
  have he : a.1 ≠ b.1 := by rw [ha]; exact hb.symm
  exact ⟨Grid.C_other 1 he,Grid.C_other 1 he.symm⟩

theorem K_power_bound (x : Site n) (p : ℕ) :
    ‖Cloud.test 1 1 (K n x ^ p)‖ ≤
      Cloud.cost (p*10) p * Cost.mass (expand n kinetic x) ^ p := by
  let G := Peak.F n
  let P := expand n kinetic x
  have hs : P.On fun l => l.length ≤ 10 := fun i hi _ => Cost.kinetic_degree x i hi
  have h := lift_ordered (k:=p) G.W G.W (Cloud.test 1 1) 0 (fun _ => P)
    (fun _ l => l.length ≤ 10) (fun _ => hs) (fun _ _ => 1) (Cloud.cost (p*10) p) (by
      intro l hl
      have hv := Cloud.vacuum_bound (List.ofFn l) (k:=p) (d:=10) List.length_ofFn.le (by
        intro w hw
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
        exact hl i)
      simpa only [Cloud.vacuum_scalar,Cloud.ordered,List.map_ofFn,Function.comp_def,
        Cloud.test_apply,LinearMap.zero_apply,sub_zero,Finset.prod_const_one,mul_one] using hv)
  rw [LinearMap.zero_apply,sub_zero,List.ofFn_const,List.prod_replicate] at h
  simp only [weighted_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

/-- A common sequence of moment bounds works at all grid sizes, for every
choice of complex coefficients on the complementary sites. -/
theorem kinetic_row : ∃ B : ℕ → ℝ, ∀ (n : ℕ) (b : Site n → ℂ),
    IID.Row (Cloud.test 1 1) (K n) b (V:ℂ) B := by
  obtain ⟨C,_,hC⟩ := Cost.mass_bounds
  refine ⟨fun p => Cloud.cost (p*10) p * C^p,fun n b =>
    ⟨vacuum_unit n,?_,K_centered n,K_variance n,?_,?_⟩⟩
  · intro x y
    by_cases he : y = x
    · subst y; exact Commute.refl _
    exact (site_factor x (local_K x) (outside_K he)).1
  · intro x p
    exact (K_power_bound x p).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Cost.mass_nonneg _) (hC n x).1 p) (Cloud.cost_pos _ _).le)
  intro x T hx p q
  have hy : (∑ y ∈ T, b y • K n y) ∈ wickSpan (Peak.F n) (fun a => a.1 ≠ x) := by
    apply Submodule.sum_mem
    intro y ht
    exact Submodule.smul_mem _ _ (outside_K (fun he => hx (he ▸ ht)))
  exact (site_factor x (wickSpan_pow (local_K x) p) (wickSpan_pow hy q)).2

#print axioms site_factor
#print axioms K_power_bound
#print axioms kinetic_row
end ADM.Split.Moment
