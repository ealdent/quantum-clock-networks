import ScalarWardAll

/-!
# A check using only second moments of commutator outputs

The polarized spatial law and the exchange of disjoint pairs are
differences of squared norms of finite superpositions. These tests
never call for bounds on an ordering before taking the commutator.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] [Fintype ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}


def sample {Z : Type*} [NormedAddCommGroup Z] (v w : Z) : ℝ :=
  (‖v+w‖^2 - ‖v-w‖^2)/4

theorem sample_eq {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (v w : Z) :
    sample v w = ⟪v,w⟫_ℝ := by
  simp only [sample,← real_inner_self_eq_norm_sq,inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right]
  rw [real_inner_comm v w]
  ring

def Stationary (T : Net ι E) : Prop :=
  ∀ X : Drift, X 2 = 0 → ∀ f g, Tendsto (fun n =>
    sample (vary T n X f) (T n g) + sample (T n f) (vary T n X g)) atTop (𝓝 0)

theorem stationary_iff : Stationary T ↔ Plane T := by
  simp only [Stationary,Plane,sample_eq]

def ExchangeTest (o i : ι) (T : Net ι E) : Prop :=
  ∀ f g, Apart (f o) (g o) → Apart (f o) (g i) → Apart (f i) (g o) → Apart (f i) (g i) →
    Tendsto (fun n => sample (T n f) (T n g) -
      sample (T n (barter o i f g)) (T n (barter o i g f))) atTop (𝓝 0)

omit [Fintype ι] in
theorem exchangeTest_iff : ExchangeTest o i T ↔ Trade o i T := by
  simp only [ExchangeTest,Trade,sample_eq]

#print axioms stationary_iff
#print axioms exchangeTest_iff
end ADM.Quantum.ScalarWard.Depth


namespace ADM.Quantum.ScalarWard.Commutator
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable {A : Scheme E}

theorem measure {k : ℕ} (hm : FiniteMoments A k) (hr : Lower (out A k))
    (hs : Depth.Stationary (out A k)) (hd : OffMoments A k)
    (he : Depth.ExchangeTest (first k) (next k) (out A k))
    (f g : R) (w : List R) (hw : w.length=k) :
    Tendsto (fun n => (A n).moment f g ((A n).word w)) atTop (𝓝 0) := by
  subst k
  have hv := (Depth.stationary_iff.mp hs).vanish (distinct w.length).symm
    (out_caps hm.second) hr (out_contact hd.off) (Depth.exchangeTest_iff.mp he) (listInput f g w)
  change Tendsto (fun n => ‖out A w.length n (listInput f g w)‖) atTop (𝓝 0) at hv
  simpa only [out_list,Stage.moment_sq,zero_pow (by decide : 2 ≠ (0:ℕ))] using hv.pow 2

#print axioms measure
end ADM.Quantum.ScalarWard.Commutator
