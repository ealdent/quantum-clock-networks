import Frontiers.time_gauge.extensions.Sixteen
import Frontiers.time_gauge.extensions.Attain

/-! A strictly positive additional error for two identical independent
states. The density matrix may vary with size, as long as the predictions
in sixteen fixed binary experiments converge. No population constraint. -/
namespace SizeTest
open Complex Filter Topology SizeRead
noncomputable section

variable {b : Triple} {f : ℝ → Triple} {ρ : ℝ → LocalState}

theorem extra (o : Winding f b)
    (valid : ∀ᶠ s in atTop, density (ρ s))
    (limits : ∀ p, ∃ d, Tendsto (fun s => expect (witness p) (iid (ρ s))) atTop (𝓝 d)) :
    ∃ p, ∀ δ, late (fun s => prob (witness p) (f s))
          (fun s => expect (witness p) (iid (ρ s))) δ → best b + loss b ≤ δ := by
  choose d l using limits
  have key : ∃ p, loss b ≤ |offset (witness p) b - d p| := by
    by_contra! bad
    have all : ∀ᶠ s in atTop, ∀ p, |expect (witness p) (residue (ρ s) b)| < loss b := by
      apply eventually_all.mpr
      intro p
      have a := ((l p).sub_const (offset (witness p) b)).abs
      have t := bad p
      rw [abs_sub_comm] at t
      filter_upwards [a.eventually (gt_mem_nhds t)] with s h
      rw [residue,expect_sub,middle_value (all_full p).1]
      exact h
    obtain ⟨s,n,h⟩ := (valid.and all).exists
    obtain ⟨p,a⟩ := discrepancy o.nz n
    exact (h p).not_ge a
  obtain ⟨p,g⟩ := key
  refine ⟨p,fun δ bound => ?_⟩
  have t := (exact_error o (all_full p).1 (l p)).mp bound
  rw [swingSize,(all_full p).2] at t
  exact (add_le_add le_rfl g).trans t

theorem fixed_iid (o : Winding f b) {D : LocalState} (h : density D) :
    ∃ p, ∀ δ, late (fun s => prob (witness p) (f s))
      (fun _ => expect (witness p) (iid D)) δ → best b + loss b ≤ δ :=
  extra o (ρ:=fun _ => D) (Eventually.of_forall fun _ => h)
    (fun _ => ⟨_,tendsto_const_nhds⟩)

theorem loss_pos (a : 0 < ‖fringe b‖) : 0 < loss b := by
  have n : b ≠ 0 := by
    rintro rfl
    simp [fringe_norm] at a
  have e := pow_pos a 2
  rw [size_from_pop] at e
  have p (i : Fin 3) : 0 ≤ pop b i := div_nonneg (sq_nonneg _) (mass_pos n).le
  have z (i : Fin 3) : 0 < pop b i := by
    apply (p i).lt_of_ne
    intro no
    fin_cases i <;> simp at no <;> rw [← no] at e <;> simp at e
  exact lt_min (mul_pos (z _) (z _)) (mul_pos (z _) (z _))

theorem pure_lower (o : Winding f b) {y : ℝ → Triple} (fit : fits y) :
    ∃ p, ∀ δ, late (fun s => prob (witness p) (f s))
      (fun s => prob (witness p) (y s)) δ → best b + loss b ≤ δ := by
  have a : ∀ᶠ s in atTop, density (ket (y s)) := by
    obtain ⟨w,T,c,n,l⟩ := fit
    filter_upwards [l.eventually_ne n] with s h
    apply ket_density
    intro e
    refine h ?_
    funext i
    simp [e,turnBy]
  have d (p : Setting) : ∃ r, Tendsto (fun s => expect (witness p) (iid (ket (y s))))
      atTop (𝓝 r) := by
    obtain ⟨c,_,v⟩ := stable (all_full p).1 fit
    simp_rw [expect_ket]
    exact ⟨_,v⟩
  have z := extra o (ρ:=fun s => ket (y s)) a d
  simpa only [expect_ket] using z

theorem numbers : best SizeIVP.balanced = Real.sqrt 2/8 ∧ loss SizeIVP.balanced = 1/8 := by
  have e : ‖(Real.sqrt 2:ℂ)‖^2 = 2 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.sq_sqrt (by norm_num)]
  constructor
  · rw [best,SizeIVP.balanced_size]
    ring
  · norm_num only [loss,pop,mass,SizeIVP.balanced,show (0:Fin 3) ≠ 1 by decide,
      show (2:Fin 3) ≠ 1 by decide,if_neg,if_true,norm_one,e,min_self]

end
end SizeTest
