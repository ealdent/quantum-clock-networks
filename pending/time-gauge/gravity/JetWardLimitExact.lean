import JetWardLimitResolution

/-! # The exact theorem on the closure of the normal-generated sector -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Stage
open TorusSpace Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Stage E)

def constant : Scheme (fun _ => E) := fun _ => A

theorem constant_cap (k : ℕ) : WordCap A.constant k :=
  fun v _ => ⟨_,norm_nonneg (A.word v),fun _ => le_rfl⟩

/-- Only the disjoint matrix tests used by the chain argument. -/
def Local : Prop :=
  ∀ f g : R, Disjoint (tsupport fun x => eval x f) (tsupport fun x => eval x g) →
    ∀ v w : List R, w.length < v.length → Even (v.length + w.length) →
      ⟪A.word v,A.bracket f g (A.word w)⟫_ℝ = 0

variable {A} {D : R → Module.End ℝ E}

theorem Local.depth (hl : A.Local) (k : ℕ) : DisjointDepth A.constant (2*k) := by
  intro f g hd v w hv hw
  have h := hl f g hd v w (by omega) ⟨k,by omega⟩
  exact (tendsto_const_nhds (x:=0)).congr' (Eventually.of_forall fun _ => h.symm)

theorem Local.of_pointwise
    (h : ∀ f g : R, Disjoint (tsupport fun x => eval x f) (tsupport fun x => eval x g) →
      ∀ v, A.bracket f g v = 0) : A.Local :=
  fun f g hs _ _ _ _ => by simp [h f g hs]

theorem exact_word (hd : A.SpatialRepresentation D) (hl : A.Local)
    (f g : R) (v : List R) : A.bracket f g (A.word v) = 0 := by
  have hr : Represented A.constant := fun _ => ⟨D,hd⟩
  have ht := (hr.control (d:=v.length) (fun j _ _ => hl.depth j)
    (fun j _ _ => A.constant_cap j)).strong (fun j _ _ => A.constant_cap j) f g v le_rfl
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

/-- The closure is taken inside the common invariant domain, which need
not be complete. Skew symmetry moves the bracket onto a fixed test. -/
theorem exact_closure (hd : A.SpatialRepresentation D) (hl : A.Local)
    (f g : R) (x : E) (hx : x ∈ closure (Submodule.span ℝ (range A.word) : Set E)) :
    A.bracket f g x = 0 := by
  let y := A.bracket f g x
  have hsub : (Submodule.span ℝ (range A.word) : Set E) ⊆
      {v : E | ⟪v,A.bracket f g y⟫_ℝ = 0} := by
    intro v hv
    change v ∈ Submodule.span ℝ (range A.word) at hv
    change ⟪v,A.bracket f g y⟫_ℝ = 0
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w,rfl⟩ := hv
      rw [A.skew,exact_word hd hl f g w]
      simp
    | zero => simp
    | add _ _ _ _ ih ik => rw [inner_add_left,ih,ik,zero_add]
    | smul _ _ _ ih => rw [real_inner_smul_left,ih,mul_zero]
  have hz : ⟪x,A.bracket f g y⟫_ℝ = 0 :=
    closure_minimal hsub (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const) hx
  rw [A.skew,neg_eq_zero] at hz
  exact inner_self_eq_zero.mp hz

#print axioms exact_word
#print axioms exact_closure
end ADM.Quantum.JetWard.Regulated.Stage
