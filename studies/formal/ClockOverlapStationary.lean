import Formal.ClockOverlapJoint

/-! Stationarity alone leaves every switch setting compatible with
the very same nonzero joint state, even at the same eigenvalue. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident
open Resident.Ring (Mask Legal coords)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] (h : 2 ≤ n) (q : Mask n) (μ : ℝ)

theorem lit_chip {u : Wave (Legal n)} {E : ℝ} {b : Bool}
    (k : ∀ v, H shift (test q) μ u v = E * u v)
    (r : plus u = if b then u else 0) :
    Stationary h q μ (display b (extend u)) E := by
  have zero : probe (blank b) (extend u) = 0 := by
    rw [probe_clean _ _ (supported _),recovered,Law.zero_mass]
    cases b <;> simp at r ⊢
    · exact r
    · funext x
      rw [minus,r,sub_self,Pi.zero_apply]
  rw [probe,sum_eq_zero_iff_of_nonneg (fun _ _ => Law.positive_mass _)] at zero
  have a (i : Fin n) : disagree i (blank b i) (extend u) = 0 :=
    (Law.zero_mass _).mp (zero i (mem_univ _))
  intro z x
  by_cases t : z = blank b
  · subst z
    simp [drive,display,embedded_eigen h q μ k,a]
  · have off : display b (extend u) z = 0 := if_neg t
    rw [zero_drive h q μ off,off,Pi.zero_apply,mul_zero]

def common : Joint n := display true (extend (plain 1))

theorem same_state : Stationary h q μ common μ :=
  lit_chip h q μ (common_mode _ _ _ _) (loud _)

theorem present (v : Position n) : common (blank true) (embed v) = 1 := by
  simpa [common,display] using congrFun (recovered (plain 1 : Wave (Legal n))) v

theorem nonzero : 0 < weight (common (n := n)) := by
  have l : extend (plain 1 : Wave (Legal n)) ≠ 0 := by
    intro e
    have k := present (coords (true,(0 : Fin n)),true)
    simp [common,display,e] at k
  refine sum_pos' (fun z _ => Law.positive_mass _) ⟨blank true,mem_univ _,?_⟩
  simpa [common,display] using lt_of_le_of_ne (Law.positive_mass _)
    (Ne.symm (mt (Law.zero_mass _).mp l))

theorem wrong_everywhere (ok : loop q = 1) (i : Fin n) :
    wrong_at q common i = weight (common (n := n)) := by
  rw [wrong_at,weight]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : z = blank true
  · subst z
    simp [blank,no ((twice q).trans ok)]
  · simp [common,display,e,Law.mass]

omit [NeZero n] in
theorem change (i : Fin n) : loop (StillGround.flip i q) = -loop q := by
  have k (j : Fin n) : sign (StillGround.flip i q j) =
      (if j = i then (-1:ℂ) else 1) * sign (q j) := by
    by_cases e : j = i
    · subst j; cases t : q i <;> simp [StillGround.flip,t]
    · simp [StillGround.flip,e]
  simp only [loop,k,prod_mul_distrib]
  simp

/-- Grant the observer the *entire* state, its energy, and all the
switches and interaction terms on any proper subset of sites. -/
theorem missing {patch : Finset (Fin n)} (i : Fin n) (missed : i ∉ patch) :
    ∃ r : Mask n, (∀ j ∈ patch, q j = r j ∧ bond q j = bond r j) ∧
      Stationary h q μ common μ ∧ Stationary h r μ common μ ∧
      (obstructed (test q) ≠ obstructed (test r)) := by
  refine ⟨StillGround.flip i q,?_,same_state _ _ _,same_state _ _ _,?_⟩
  · intro j p
    have d : j ≠ i := fun t => missed (t ▸ p)
    have e : q j = StillGround.flip i q j := (if_neg d).symm
    have eq (x : Raw n) : place q j x = place (StillGround.flip i q) j x := by
      funext l
      simp only [place,← e]
    exact ⟨e,by funext x; simp only [bond,eq]⟩
  · rw [obstructed,obstructed,twice,twice,change]
    rcases alternatives q with e|e <;> norm_num [e]

end ClockNetwork.Overlap.Book
