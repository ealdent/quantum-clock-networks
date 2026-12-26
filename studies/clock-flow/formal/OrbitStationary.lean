import ClockFlow.OrbitCommuting

/-! A full-rank stationary input with and without its reference.
The joint prescription can fix one channel, the marginal one cannot. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
open scoped MatrixOrder
variable {P : Type*} {f g : P → Operator I}

theorem many_devices [Nonempty I] (a : table D H f g U) (p : ∀ i, (f i).IsHermitian)
    (c : ∀ i j, Commute (f i) (f j)) (d : ∀ i, f i ∈ options D H)
    (v : allowed H V) (b : selectable D (channel V)) (n : channel V ≠ id) :
    ¬ (devices D H f g).Countable := by
  intro k
  exact n (all_idle.mp ((commuting_inputs p c d).mp ((device_count a).mp k)) V v b)

theorem density_many [Nonempty I] {k : K} (p : A.IsHermitian) (h : D k=A)
    (c : A ∈ symmetries H) (a : allowed H U) (b : selectable D (channel U))
    (v : allowed H V) (w : selectable D (channel V)) (n : channel V≠id) :
    ¬ (devices D H (fun _ : Unit => A) (fun _ => channel U A)).Countable := by
  have d := supplied (D:=D) k (H:=H) (by rwa [h])
  rw [h] at d
  exact many_devices (table_test.mpr ⟨a,b,fun _ => rfl⟩)
    (fun _ => p) (fun _ _ => Commute.refl _) (fun _ => d) v w n

omit [DecidableEq J] in
theorem reference_gap [Nonempty I] {k : K} (h : D k=M*Mᴴ)
    (c : M*Mᴴ ∈ symmetries H) (p : IsUnit (M*Mᴴ))
    (a : allowed H U) (b : selectable D (channel U)) (n : channel U≠id) :
    solutions D H M (U*M) = {channel U} ∧
      ¬ (devices D H (fun _ : Unit => M*Mᴴ) (fun _ => channel U (M*Mᴴ))).Countable := by
  refine ⟨?_,density_many (isHermitian_mul_conjTranspose_self _) h c a b a b n⟩
  have q := only_solution ((supplied_support h c).mpr p) (U*M)
  have m : channel U ∈ solutions D H M (U*M) := ⟨_,a,b,rfl,rfl⟩
  exact Set.ext fun F => ⟨fun z => q z m,fun r => (show F=channel U from r).symm ▸ m⟩

end ClockFlow.Conserving
