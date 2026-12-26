import Formal.ClockResidentNeighbour

/-! A second interference sign bounds the weight of mismatches even
with unknown phases. The bound is on actual answer disagreements
for the chosen hidden data, not switches between equal-valued lamps. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Side
open StillGround Finset
variable {m : ℕ} [NeZero m] {A : RecordRule (2*m)} {f : Point (2*m) → ℂ}

def dressed (A : RecordRule (2*m)) (a : Mask (2*m)) (u : Input m) :=
  control a (A a u)

theorem dark (ha : TestBlank A) : TestBlank (dressed A) := by
  intro k a u h
  rw [dressed,keeps,ha k a u h]

theorem rotated (hf : Supported A f) : Supported (dressed A) (f ∘ C) := by
  rintro ⟨a,u,d⟩ h
  apply hf
  intro e
  apply h
  obtain ⟨s,t⟩ := (valid A a u (control a d)).mp e
  exact (valid _ _ _ _).mpr ⟨s,by rw [dressed,← t,twice]⟩

theorem rotated_amp (e : Edge m) (u : Input m) (t : Bool) :
    amp (dressed A) (f ∘ C) e u t = amp A f e u t := by
  simp [amp,dressed,row,C,twice]

theorem rotated_weight (e : Edge m) (u : Input m) :
    weight (dressed A) (f ∘ C) e u = weight A f e u := by
  simp only [weight,rotated_amp]

/-- The unselected marks coincide in the second coordinates exactly
when in the first they disagree at the specified neighbour alone. -/
theorem test (e : Edge m) (u : Input m) :
    aligned (dressed A) e u ↔
    ∀ j, j ≠ site e.2 →
      (A (endAt e false).val u j ≠ A (endAt e true).val u j ↔
        j = near (endAt e false).val) := by
  rw [← match_end (A := dressed A) e u false, Match]
  have s : near (endAt e true).val = near (endAt e false).val := by
    rw [ends,← on_pair e false,stable]
  have t : (endAt e true).val (site e.2) = !(endAt e false).val (site e.2) := by
    rw [ends]; simp [StillGround.flip]
  rw [← ends]
  simp only [dressed,control,s,on_pair,t]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  have inv (a b : Bool) : (a = !b) ↔ a ≠ b := by cases a <;> cases b <;> decide
  by_cases k : j = near (endAt e false).val <;>
    cases (endAt e false).val (site e.2) <;> simp [StillGround.flip,k,inv]

theorem disjoint (e : Edge m) (u : Input m) (h : aligned A e u) :
    ¬ aligned (dressed A) e u := by
  intro k
  have ne := untouched (endAt e false).val e.2
  have he := (test e u).mp k _ ne
  have g := (match_end e u false).mpr h _ ne
  rw [← ends] at g
  exact (he.mpr rfl) g

/-- The substitute model changes at most that one off-site answer. -/
theorem confined (e : Edge m) (u : Input m) (j : Fin (2*m)) (hj : j ≠ site e.2)
    (h : rival (endAt e false).val u j ≠ rival (endAt e true).val u j) :
    j = near (endAt e false).val := by
  rw [near,on_pair]
  apply chooses_old
  rw [ends] at h
  let a := (endAt e false).val
  let i := site e.2
  have s : StillGround.flip i a j = a j := by simp [StillGround.flip,hj,i]
  change rival a u j ≠ rival (StillGround.flip i a) u j at h
  simp only [rival,wired,plain,see,world,swapLamps,ink,s] at h
  change NextTo i j ∧ a j = true
  constructor
  · rw [← switch_iff]
    intro t
    exact h (by rw [t])
  · cases b : a j
    · simp [b] at h
    · rfl

theorem complementary (e : Edge m) (u : Input m) :
    aligned (dressed rival) e u ↔ ¬ aligned rival e u := by
  refine ⟨fun g h => disjoint e u h g, fun h => (test e u).mpr ?_⟩
  rw [← match_end e u false,Match,← ends] at h
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  intro k hk
  exact ⟨confined e u k hk,fun hk' => by rw [hk',← confined e u j hj h]; exact h⟩

theorem allocation (hf : Supported A f) :
    agreement A f + agreement (dressed A) (f ∘ C) ≤ Law.mass f := by
  rw [total hf,agreement,agreement,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [rotated_weight]
  by_cases h : aligned A e u
  · simp [h,disjoint e u h]
  · have p : 0 ≤ weight A f e u :=
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    simp only [h,if_false,zero_add]
    split
    · exact le_rfl
    · exact p

theorem interval (ha : TestBlank A) (hf : Supported A f) :
    |signal f| ≤ q * agreement A f ∧
    |signal (f ∘ C)| ≤ q * (Law.mass f - agreement A f) := by
  refine ⟨certified ha hf,(certified (dark ha) (rotated hf)).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ q_pos.le
  linarith [allocation hf]

theorem honest_null (hf : Supported plain f) :
    signal (f ∘ C) = 0 := by
  have g : agreement plain f = Law.mass f := by
    rw [total hf]
    simp [agreement,aligned,faithful]
  have h := (interval (at_sites plain_dark) hf).2
  rw [g,sub_self,mul_zero] at h
  exact abs_nonpos_iff.mp h

end ClockNetwork.Resident.Ring.Side
