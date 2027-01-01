import GowdyOrbitMeter
import GowdyOrbitPack

/-! # A vanishing pilot for missing harmonics on a fixed finite design

Only a jointly zero pair at a selected site is changed. The extra amplitude
lies entirely on the cosine axis. In particular every nonzero pair retains
its original size and direction.
-/
noncomputable section
namespace ADM.Gowdy.OrbitPilot
open OrbitPack OrbitMeter UV Finset Filter
open Real (sin cos)
open scoped Topology BigOperators
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3100
set_option maxRecDepth 3100

variable {X Y X' Y' : ℕ → ℝ} {S W : Finset ℕ} {i : ℕ} {R C ε : ℝ}

def Xnew (S : Finset ℕ) (X Y : ℕ → ℝ) (R : ℝ) (i : ℕ) : ℝ :=
  if i ∈ S ∧ X i = 0 ∧ Y i = 0 then 1/R else X i

def Ynew (_S : Finset ℕ) (_X Y : ℕ → ℝ) (_R : ℝ) : ℕ → ℝ := Y

def pilotBudget (S : Finset ℕ) : ℝ := ∑ i ∈ S, (freq i)^2

theorem pilotBudget_nonneg (S : Finset ℕ) : 0 ≤ pilotBudget S :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem outside (hi : i ∉ S) (X Y : ℕ → ℝ) (R : ℝ) :
    Xnew S X Y R i = X i ∧ Ynew S X Y R i = Y i := by
  simp [Xnew,Ynew,hi]

theorem unchanged (h : ¬ (X i = 0 ∧ Y i = 0)) (S : Finset ℕ) (R : ℝ) :
    Xnew S X Y R i = X i ∧ Ynew S X Y R i = Y i :=
  ⟨if_neg (fun he => h he.2),rfl⟩

theorem inserted (hi : i ∈ S) (hx : X i = 0) (hy : Y i = 0) (R : ℝ) :
    Xnew S X Y R i = 1/R ∧ Ynew S X Y R i = 0 :=
  ⟨if_pos ⟨hi,hx,hy⟩,hy⟩

private theorem old_radius_pos (h : ¬ (X i = 0 ∧ Y i = 0)) :
    0 < radius X Y i := by
  apply Real.sqrt_pos_of_pos
  by_cases hx : X i = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero fun hy => h ⟨hx,hy⟩)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

theorem radius_pos (hi : i ∈ S) (X Y : ℕ → ℝ) (hR : 0 < R) :
    0 < radius (Xnew S X Y R) (Ynew S X Y R) i := by
  by_cases h : X i = 0 ∧ Y i = 0
  · obtain ⟨hx,hy⟩ := inserted hi h.1 h.2 R
    rw [radius,hx,hy]
    positivity
  obtain ⟨hx,hy⟩ := unchanged h S R
  rw [radius,hx,hy]
  exact old_radius_pos h

/-- There is a single threshold for all sites of a finite design, including
when it is empty or all its original signals are zero. -/
theorem radius_eventually (S : Finset ℕ) (X Y : ℕ → ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ i ∈ S, 1/R ≤ radius (Xnew S X Y R) (Ynew S X Y R) i := by
  apply (eventually_all_finset S).mpr
  intro i hi
  by_cases h : X i = 0 ∧ Y i = 0
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    obtain ⟨hx,hy⟩ := inserted hi h.1 h.2 R
    rw [radius,hx,hy,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq (by positivity)]
  have ht : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [ht.eventually_le_const (old_radius_pos h)] with R hR
  obtain ⟨hx,hy⟩ := unchanged h S R
  rw [radius,hx,hy]
  exact hR

theorem tail_eq (S : Finset ℕ) (X Y : ℕ → ℝ) (R : ℝ) :
    ∀ᶠ i in atTop, Xnew S X Y R i = X i ∧ Ynew S X Y R i = Y i := by
  filter_upwards [eventually_gt_atTop (S.sup id)] with i hi
  exact outside (fun hi' => (not_lt_of_ge (le_sup (f := id) hi')) hi) X Y R

theorem summable_weighted (S : Finset ℕ) (R : ℝ)
    (h : Summable (fun i => (freq i)^2 * (X i^2 + Y i^2))) :
    Summable (fun i => (freq i)^2 * (Xnew S X Y R i^2 + Ynew S X Y R i^2)) := by
  apply h.congr_atTop
  filter_upwards [tail_eq S X Y R] with i hi
  rw [hi.1,hi.2]

theorem summable_sq (S : Finset ℕ) (R : ℝ)
    (h : Summable (fun i => X i^2 + Y i^2)) :
    Summable (fun i => Xnew S X Y R i^2 + Ynew S X Y R i^2) := by
  apply h.congr_atTop
  filter_upwards [tail_eq S X Y R] with i hi
  rw [hi.1,hi.2]

#print axioms Xnew
#print axioms Ynew
#print axioms pilotBudget
#print axioms pilotBudget_nonneg
#print axioms outside
#print axioms unchanged
#print axioms inserted
#print axioms radius_pos
#print axioms radius_eventually
#print axioms tail_eq
#print axioms summable_weighted
#print axioms summable_sq

end ADM.Gowdy.OrbitPilot
