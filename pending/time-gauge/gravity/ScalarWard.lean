import ScalarWardBoundary
import ScalarWardMeasurements

/-!
# Ordinary scalar lapses on positive regulated spaces

The fourth-order example isolates the extra locality needed after the
three-slot obstruction. Even the commutator Gram tests and off-contact
second moments do not imply the exchange of two disjoint commutators.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000

open JetWard.Regulated.Ordered Commutator
set_option maxRecDepth 4300

local notation "br" => JetWard.Regulated.comm

theorem squares : Squares A := squares_iff.mpr (from_mixed (weak (by decide)))

theorem stationary : Depth.Stationary (out A 2) := by
  apply Depth.stationary_iff.mpr
  exact Depth.PlaneTests.plane (A:=A) (k:=4) (fun X _ => weak (by decide) X) _ _

theorem exchange_fails : ¬ Depth.ExchangeTest (Ordered.first 2) (next 2) (out A 2) := by
  intro hw
  obtain ⟨f,g,k,l,r,hr,hlim⟩ := survives
  have hz := Commutator.measure finite (exchange_regular smeared _ _).lower
    stationary local_moments hw f g [k,l] rfl
  exact hr.ne (tendsto_nhds_unique hz hlim)

private theorem skew_mtx {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] (A : Scheme E) (n : ℕ)
    (f g h k : R) (x y : E n) :
    ⟪(A n).bracket h k x,(A n).bracket f g y⟫_ℝ -
      ⟪(A n).bracket f g x,(A n).bracket h k y⟫_ℝ =
      ⟪x, br (brackets A f g) (brackets A h k) n y⟫_ℝ := by
  change _ = ⟪x, (A n).bracket f g ((A n).bracket h k y) -
    (A n).bracket h k ((A n).bracket f g y)⟫_ℝ
  rw [inner_sub_right,Stage.skew _ f g x,Stage.skew _ h k x]
  rw [real_inner_comm ((A n).bracket h k y),real_inner_comm ((A n).bracket f g y)]
  ring

theorem disjoint_witness :
    ∃ f g h k : R, Apart f h ∧ Apart f k ∧ Apart g h ∧ Apart g k ∧
    ∃ (v w : List R) (r : ℝ), v.length=2 ∧ w.length=2 ∧ r ≠ 0 ∧
      Tendsto (fun n => ⟪(A n).word v,
        br (brackets A f g) (brackets A h k) n ((A n).word w)⟫_ℝ) atTop (𝓝 r) := by
  have hx : ¬ BetweenAt A 2 :=
    fun he => exchange_fails (Depth.exchangeTest_iff.mpr he.trade)
  unfold BetweenAt Within at hx
  push_neg at hx
  obtain ⟨f,g,h,k,hf,ef,hg,eg,v,w,hv,hw,ne⟩ := hx
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hv
  obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp hw
  have hlim := ((comm_limit h k a b).limit.inner (𝕜:=ℝ) (comm_limit f g c d).limit).sub
    ((comm_limit f g a b).limit.inner (𝕜:=ℝ) (comm_limit h k c d).limit)
  let r := ⟪top (2*vol h k a b),top (2*vol f g c d)⟫_ℝ -
    ⟪top (2*vol f g a b),top (2*vol h k c d)⟫_ℝ
  have ht : Tendsto (fun n => ⟪(A n).word [a,b],
      br (brackets A f g) (brackets A h k) n ((A n).word [c,d])⟫_ℝ) atTop (𝓝 r) := by
    apply hlim.congr'
    filter_upwards with n
    exact skew_mtx A n f g h k _ _
  exact ⟨f,g,h,k,hf,ef,hg,eg,_,_,r,rfl,rfl,fun e => ne (by rwa [e] at ht),ht⟩

#print axioms squares
#print axioms stationary
#print axioms exchange_fails
#print axioms disjoint_witness
end ADM.Quantum.ScalarWard.Four
