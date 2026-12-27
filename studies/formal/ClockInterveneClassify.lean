import Formal.ClockInterveneConstruct

/-! Exact classifications for agreement rates. For a full two-bit
table a stationary product explanation forces fair local answers.
The other two classifications lift exactly on that same fair slice. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset

theorem joint_iff (p : Profile) :
    (∃ ρ, State ρ ∧ Invariant whole ρ ∧ rates ρ = p) ↔
      diamond (sumPart p) (diffPart p) := by
  constructor
  · rintro ⟨ρ,s,-,rfl⟩
    exact diamond_bound s
  intro h
  obtain ⟨s,t,_,a,b⟩ := joint_example h
  exact ⟨_,s,t,predict s a b⟩

theorem never_by_rates (ρ : Table Box) (s : State ρ) :
    ∃ σ, State σ ∧ Invariant whole σ ∧ rates σ = rates ρ :=
  (joint_iff _).mpr (diamond_bound s)

theorem independent_iff (p : Profile) :
    (∃ ρ, State ρ ∧ Independent ρ ∧ rates ρ = p) ↔
      productRegion (sumPart p) (diffPart p) := by
  constructor
  · rintro ⟨ρ,s,h,rfl⟩
    rw [(read_both s).1,(read_both s).2,← show separate ρ = ρ from h]
    exact product_bound (left_state s) (right_state s)
  intro h
  obtain ⟨s,t,_,a,b⟩ := product_example h
  exact ⟨_,s,t,predict s a b⟩

theorem stationary_iff (p : Profile) :
    (∃ ρ, State ρ ∧ Independent ρ ∧ Invariant whole ρ ∧ rates ρ = p) ↔
      disk (sumPart p) (diffPart p) := by
  constructor
  · rintro ⟨ρ,s,h,u,rfl⟩
    exact stationary_disk s h u
  intro h
  obtain ⟨s,t,_,a,b⟩ := product_example (disk_product h)
  exact ⟨_,s,t,product_fixed h,predict s a b⟩

theorem stationary_records_iff (q : Data) :
    (∃ ρ, State ρ ∧ Independent ρ ∧ Invariant whole ρ ∧ records ρ = q) ↔
    q = fairTable (observed q) ∧ disk (sumPart (observed q)) (diffPart (observed q)) := by
  constructor
  · rintro ⟨ρ,s,h,u,rfl⟩
    rw [measured]
    exact ⟨balanced_table s (stationary_balanced h u),stationary_disk s h u⟩
  rintro ⟨k,p⟩
  obtain ⟨ρ,s,h,u,e⟩ := (stationary_iff _).mpr p
  exact ⟨ρ,s,h,u,by rw [balanced_table s (stationary_balanced h u),e,← k]⟩

theorem independent_records_iff {q : Data} (k : q = fairTable (observed q)) :
    (∃ ρ, State ρ ∧ Independent ρ ∧ records ρ = q) ↔
      productRegion (sumPart (observed q)) (diffPart (observed q)) := by
  constructor
  · rintro ⟨ρ,s,h,rfl⟩
    rw [measured]
    exact (independent_iff _).mp ⟨ρ,s,h,rfl⟩
  intro p
  obtain ⟨s,t,b,a,d⟩ := product_example p
  exact ⟨_,s,t,by rw [balanced_table s b,predict s a d,← k]⟩

theorem joint_records_iff {q : Data} (k : q = fairTable (observed q)) :
    (∃ ρ, State ρ ∧ Invariant whole ρ ∧ records ρ = q) ↔
      diamond (sumPart (observed q)) (diffPart (observed q)) := by
  constructor
  · rintro ⟨ρ,s,-,rfl⟩
    rw [measured]
    exact diamond_bound s
  intro p
  obtain ⟨s,t,b,a,d⟩ := joint_example p
  exact ⟨_,s,t,by rw [balanced_table s b,predict s a d,← k]⟩

theorem full_imitation (ρ : Table Box) (s : State ρ) :
    ∃ σ, State σ ∧ Invariant whole σ ∧ records σ = records ρ :=
  ⟨cut whole ρ,cut_state _ s,fixed _ _,by
    funext a b r t
    rw [records,same_counts,records]⟩

end ClockNetwork.Intervene.PairTest
