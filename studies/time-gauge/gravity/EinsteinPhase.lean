import EinsteinPhaseGrid
import EinsteinConeTail

/-! # The critical cone test with two oscillating endpoints -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open Filter Flow.DeSitter Flow.DeSitter.Torus EinsteinVertex.Collinear
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 850000

private theorem grid_mass {n : ℕ} {C D : ℝ} (hn : 0 < n) (hD : 0 < D)
    (hC : 0 < C) (G : Grid n → ℂ)
    (h : ∀ z, C / (14 * (D*n))^3 ≤ ‖G z‖) :
    (C / (14*D)^3)^2 ≤ ∑ z : Grid n, ‖G z‖^2 := by
  calc
    _ = ∑ _ : Grid n, (C / (14 * (D*n))^3)^2 := by
      rw [Finset.sum_const,Finset.card_univ,grid_card,nsmul_eq_mul,Nat.cast_pow]
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (by positivity) (h z) 2

/-- A critical lower bound need only hold where the separated endpoint
phases have a fixed nonzero difference. The threshold is independent of
the coefficient family, the size of its lower bound and the cutoff. -/
theorem phase_test (e : Catalog) (c s t : ℝ) (he : eta c s ≠ eta c t)
    (A B : ℂ) (hne : A ≠ 0 ∨ B ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Ordered e → ℂ) (C R : ℝ), 0 < C →
      (∀ g : Triad, (frequencies g).sum / 10 ≤ (frequencies g).x →
        (frequencies g).sum / 10 ≤ (frequencies g).y →
        (frequencies g).sum / 10 ≤ (frequencies g).z →
        (1/200:ℝ) * (frequencies g).sum ^ 2 ≤ |V g| →
        R ≤ (frequencies g).sum →
        δ ≤ ‖A * Window.oscillation c (frequencies g).sum t -
          B * Window.oscillation c (frequencies g).sum s‖ →
        C / (frequencies g).sum ^ 3 ≤ ‖F (Burst.orient e g)‖) →
      ¬ Summable (fun g => ‖F g‖^2) := by
  classical
  obtain ⟨δ,hδ,D,hD,grid⟩ := phase_grid c s t he A B hne
  refine ⟨δ,hδ,fun F C R hC h hs => ?_⟩
  obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.mp hs ((C / (14*(D:ℝ))^3)^2) (by positivity)
  have high : ∀ᶠ n : ℕ in atTop, ∀ g ∈ T, (frequencies g.val).sum < n :=
    (eventually_all_finset _).mpr fun g _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n,⟨hn,ht⟩,hr⟩ := (((eventually_gt_atTop (0:ℕ)).and high).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R))).exists
  obtain ⟨f,hi,hg⟩ := grid n hn
  let k (z : Grid n) := Burst.orient e (f z)
  have inj : Function.Injective k := by
    intro x y eq
    apply hi
    change (f x).support = (f y).support
    rw [← orient_support e (f x),← orient_support e (f y)]
    exact congrArg (fun g : Ordered e => g.val.support) eq
  have hL : 0 < (D:ℝ)*n := by positivity
  have scale : (n:ℝ) ≤ (D:ℝ)*n :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD)
  have sep : Disjoint (Finset.univ.image k) T := by
    apply Finset.disjoint_left.mpr
    intro g hmem he
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hmem
    have short := ht _ he
    unfold k at short
    rw [orient_sum] at short
    exact (not_lt_of_ge (scale.trans ((hg z).1.ratio hL).1)) short
  have small := hT _ sep
  rw [Finset.sum_image inj.injOn,Real.norm_eq_abs] at small
  have mass := grid_mass hn (Nat.cast_pos.mpr hD) hC (fun z => F (k z)) (by
    intro z
    obtain ⟨lo,up,hx,hy,hz,hv⟩ := (hg z).1.ratio hL
    have hp := (frequencies (f z)).positive
    refine le_trans ?_ (h (f z) hx hy hz hv (hr.trans (scale.trans lo)) (hg z).2)
    exact div_le_div_of_nonneg_left hC.le (pow_pos hp 3) (pow_le_pow_left₀ hp.le up 3))
  exact (not_lt_of_ge (mass.trans (le_abs_self _))) small

#print axioms phase_test

end ADM.Quantum.HJ.TensorCubic.Shell
