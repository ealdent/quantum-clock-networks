import JetWardOrder
import JetWardComplex

/-! # A single integrated local coefficient has finite sliding order -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 185000
set_option maxHeartbeats 1130000

variable {ι : Type} [eqι : DecidableEq ι] {S : Finset ι} {a : (ι → R) → L}

theorem Local.linear (ha : Local S a) {i : ι} (hi : i ∈ S) (f : ι → R) :
    ∃ F : R →ₗ[ℝ] L, ∀ r, a (Function.update f i r) = F r := by
  induction ha with
  | zero S => exact ⟨0,fun _ => rfl⟩
  | const _ => exact (Finset.notMem_empty _ hi).elim
  | slot j =>
    rw [Finset.mem_singleton] at hi
    subst j
    exact ⟨region.constant.toLinearMap,by intro r; dsimp only; rw [Function.update_self]; rfl⟩
  | add _ _ ih ik =>
    obtain ⟨F,hf⟩ := ih hi
    obtain ⟨G,hg⟩ := ik hi
    exact ⟨F+G,fun r => congrArg₂ (·+·) (hf r) (hg r)⟩
  | neg _ ih =>
    obtain ⟨F,hf⟩ := ih hi
    refine ⟨(Algebra.lmul ℝ L (-1)).comp F,?_⟩
    intro r
    dsimp only
    rw [hf]
    change -(F r) = (-1:L) * F r
    ring
  | @mul S T x y hx hy hd ih ik =>
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨F,hf⟩ := ih h
      refine ⟨(Algebra.lmul ℝ L (y f)).comp F,?_⟩
      intro r
      dsimp only
      rw [hf,hy.support i (Finset.disjoint_left.mp hd h),mul_comm]
      rfl
    · obtain ⟨F,hf⟩ := ik h
      refine ⟨(Algebra.lmul ℝ L (x f)).comp F,?_⟩
      intro r
      dsimp only
      rw [hf,hx.support i (Finset.disjoint_left.mp hd.symm h)]
      rfl
  | deriv j _ ih =>
    obtain ⟨F,hf⟩ := ih hi
    exact ⟨(region.space.d j).toLinearMap.comp F,fun r => congrArg _ (hf r)⟩

/-- One integrated label with differential dependence on exactly the indicated
test slots, including the zero family. -/
def AtomLocal (S : Finset ι) (T : (ι → R) → Wave) :=
  ∃ a, Local S a ∧ ∀ f, T f = atom (a f)

theorem AtomLocal.zero (S : Finset ι) : AtomLocal S (fun _ => 0) :=
  ⟨_,.zero _,fun _ => atom_zero.symm⟩

theorem AtomLocal.sub {T U : (ι → R) → Wave} (h : AtomLocal S T) (g : AtomLocal S U) :
    AtomLocal S (fun f => T f - U f) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,q⟩ := g
  refine ⟨_,ha.sub hb,?_⟩
  intro f
  dsimp only
  rw [e,q,sub_eq_iff_eq_add,← atom_add,show a f - b f + b f = a f by ring]

theorem AtomLocal.add {T U : (ι → R) → Wave} (h : AtomLocal S T) (g : AtomLocal S U) :
    AtomLocal S (fun f => T f + U f) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,q⟩ := g
  exact ⟨_,ha.add hb,fun f => (congrArg₂ (·+·) (e f) (q f)).trans (atom_add _ _).symm⟩

variable [Fintype ι] {T : (ι → R) → Wave}

theorem Order.bound {k : ℕ} (h : Order Finset.univ k a) (o : ι) : Bound o k a := by
  induction k generalizing a with
  | zero => exact h
  | succ k ih =>
    intro i t _
    rw [show slide o i t a = (fun f => lower i t a f - lower o t a f) by
      funext f; unfold slide lower; ring]
    exact ih ((h i (Finset.mem_univ _) t).sub (h o (Finset.mem_univ _) t))

theorem AtomLocal.bound (h : AtomLocal Finset.univ T) (o : ι) : ∃ k, Bound o k T := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨k,hk⟩ := ha.order
  rw [show T = (fun f => atomLinear (a f)) from funext e]
  exact ⟨k,(hk.bound o).map atomLinear⟩

def asFamily (h : AtomLocal Finset.univ T) : Family ι Wave where
  toFun := T
  map_update_add' := by
    intro eι f i x y
    have he : eι = eqι := Subsingleton.elim _ _
    subst eι
    obtain ⟨a,ha,e⟩ := h
    obtain ⟨F,hf⟩ := ha.linear (Finset.mem_univ i) f
    rw [e,e,e,hf,hf,hf,map_add,atom_add]
  map_update_smul' := by
    intro eι f i r x
    have he : eι = eqι := Subsingleton.elim _ _
    subst eι
    obtain ⟨a,ha,e⟩ := h
    obtain ⟨F,hf⟩ := ha.linear (Finset.mem_univ i) f
    rw [e,e,hf,hf,map_smul,atom_smul]

theorem asFamily_apply (h : AtomLocal Finset.univ T) (f : ι → R) :
    asFamily h f = T f := rfl

#print axioms Local.linear
#print axioms AtomLocal.sub
#print axioms AtomLocal.bound
#print axioms asFamily
end ADM.Quantum.JetWard
