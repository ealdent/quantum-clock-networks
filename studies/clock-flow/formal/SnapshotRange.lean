import ClockFlow.SnapshotActivity

/-! All intermediate disagreement probabilities and the exact
criterion for disagreement on every occupied pair. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}
variable {A C S : Finset I}
variable [DecidableEq E] [DecidableEq B] {e : E} {r : B}
variable [Fintype E] [Fintype B]

def activity (b : I → B) (w : I → I → ℝ) := 1-mean w (equalMark b)

theorem full_range (d : I → E) (b : I → B) (h : ∀ i, 0≤p i) (s : ∑ i, p i=1) (x : ℝ) :
    (∃ w, Law d p w ∧ unordered w ∧ activity b w=x) ↔ x ∈ Set.Icc 0 (1-least d b p) := by
  classical
  constructor
  · rintro ⟨_,a,_,rfl⟩
    have r := a.bounds b
    rw [s] at r
    exact ⟨sub_nonneg.mpr r.2,sub_le_sub_left r.1 1⟩
  rintro ⟨l,r⟩
  have z : unordered (still p) := by
    intro i j
    by_cases n : i=j
    · subst j; rfl
    simp [still,n,Ne.symm n]
  have t : mean (still p) (equalMark b)=1 := by rw [mean_still]; simpa [equalMark] using s
  by_cases v : x=0
  · exact ⟨_,static_law d h,z,by rw [activity,t,sub_self,v]⟩
  obtain ⟨w,a,u,m⟩ := minimum_agreement d b h
  have q := (lt_of_le_of_ne l (Ne.symm v)).trans_le r
  have j : x/(1-least d b p) ∈ Set.Icc 0 1 := ⟨div_nonneg l q.le,
    (div_le_iff₀ q).mpr (by rwa [one_mul])⟩
  refine ⟨_,(static_law d h).mix_ok a j,?_,?_⟩
  · intro i k; rw [mix,mix,u i k,z i k]
  rw [activity,mix_mean,m,t]
  have f := div_mul_cancel₀ x q.ne'
  linarith

omit [Fintype E] [Fintype B] in
theorem always_different (d : I → E) (b : I → B) (h : ∀ i, 0≤p i) :
    (∃ w, Law d p w ∧ unordered w ∧ ∀ i j, 0<w i j → b i≠b j) ↔
      ∀ e r, 2*mass p (part d b e r) ≤ mass p (sector d e) := by
  constructor
  · rintro ⟨w,a,_,u⟩ e r
    have k : box w (part d b e r) (part d b e r) ≤ 0 := by
      by_contra! g
      obtain ⟨i,t,j,m,q⟩ := witness g
      exact u i j q ((mem_filter.mp t).2.trans (mem_filter.mp m).2.symm)
    exact sub_nonpos.mp ((le_max_right _ _).trans ((a.floor b e r).trans k))
  intro c
  obtain ⟨w,a,l,k⟩ := attain_all d b h
  refine ⟨w,a,l,?_⟩
  intro i j v r
  let A := part d b (d i) (b i)
  have u : i ∈ A := by simp [A,part,sector]
  have t : j ∈ A := by simp [A,part,sector,← a.same v.ne',← r]
  have m : 0<box w A A := sum_pos' (fun _ _ => sum_nonneg fun _ _ => a.pos _ _)
    ⟨_,u,sum_pos' (fun _ _ => a.pos _ _) ⟨_,t,v⟩⟩
  unfold A at m
  rw [k,forced,max_eq_left (sub_nonpos.mpr (c _ _))] at m
  exact m.false

end ClockFlow.Snapshot
