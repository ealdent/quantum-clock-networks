import JetWardConnected
import JetWardLocalGamma

/-! # Arbitrary Lie trees of the actual half-density Hamiltonians are connected -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ Half
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 1250000

variable (u : Interaction) (Λ : ℝ)

private theorem mult_comm_apply (a b : L) (ψ : Wave) :
    mult a (mult b ψ) = mult b (mult a ψ) := LinearMap.congr_fun (mult_comm a b) ψ

private theorem first (N : R) (a : L) :
    br (halfH u Λ N) (mult a) = br (halfK N) (mult a) := by
  apply LinearMap.ext
  intro ψ
  rw [br_apply,br_apply,halfH_base,LinearMap.add_apply,LinearMap.add_apply,map_add,
    mult_comm_apply (halfU _ _ _) a]
  abel

private theorem first_seed (N : R) (a : L) : br (halfH u Λ N) (mult a) seed = 0 := by
  rw [first,br_apply,mult_seed,halfK_atom,halfK_seed,map_zero]
  abel

private theorem second_seed (N : R) (a b : L) :
    br (br (halfH u Λ N) (mult a)) (mult b) seed =
      atom ((-2:ℝ) • halfGamma N a b) := by
  rw [first,halfK_double,LinearMap.smul_apply,mult_seed,atom_smul]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul,smul_eq_mul,
    Complex.ofReal_neg,Complex.ofReal_ofNat]

private theorem third (N : R) (a b e : L) :
    br (br (br (halfH u Λ N) (mult a)) (mult b)) (mult e) = 0 := by
  rw [first,halfK_double]
  apply LinearMap.ext
  intro ψ
  rw [br_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    mult_comm_apply (halfGamma _ _ _) e,LinearMap.zero_apply]
  abel

variable {ι : Type} [DecidableEq ι]

def normalOp (i : ι) : Ops ι := fun f => halfH u Λ (f i)

theorem normal_connected (i : ι) : Connected {i} (normalOp u Λ i) := by
  intro k
  match k with
  | 0 =>
    exact ⟨_,((Local.slot i).mul_right factor).mul_right (energyDensity u Λ),
      fun f => halfH_seed u Λ (f i)⟩
  | 1 =>
    intro S a _ _
    refine ⟨_,Local.zero _,?_⟩
    intro f
    exact (first_seed u Λ (f i) (a f)).trans atom_zero.symm
  | 2 =>
    intro S a ha hd T b hb he
    obtain ⟨hi,hst⟩ := Finset.disjoint_union_left.mp he
    have hγ := local_gamma ha hb hst
    have hf := ((Local.slot i).mul_right factor).mul hγ (Finset.disjoint_union_right.mpr ⟨hd,hi⟩)
    rw [Finset.union_assoc]
    refine ⟨_,hf.smul (-2),?_⟩
    intro f
    have e := second_seed u Λ (f i) (a f) (b f)
    rw [halfGamma_eq] at e
    exact e
  | k+3 =>
    intro S a _ _ T b _ _ U e _ _
    rw [show hit (hit (hit (normalOp u Λ i) a) b) e = fun _ => 0 from
      funext fun f => third u Λ (f i) (a f) (b f) (e f)]
    exact Contact.zero _ _

/-- Every occurrence has a different input slot. Equal lapse values remain
permitted at evaluation. Bracketing and the order of the leaves are free. -/
inductive LieFamily : Finset ι → Ops ι → Prop
  | normal (i : ι) : LieFamily {i} (normalOp u Λ i)
  | bracket {S T : Finset ι} {P Q : Ops ι} :
      LieFamily S P → LieFamily T Q → Disjoint S T → LieFamily (S ∪ T) (join P Q)

variable {u Λ} {S : Finset ι} {P : Ops ι}

theorem LieFamily.connected (h : LieFamily u Λ S P) : Connected S P := by
  induction h with
  | normal i => exact normal_connected u Λ i
  | bracket _ _ hd ih ik => exact ih.bracket ik hd

theorem LieFamily.support (h : LieFamily u Λ S P) (i : ι) (hi : i ∉ S)
    (f : ι → R) (v : R) : P (Function.update f i v) = P f := by
  induction h with
  | normal j =>
    rw [normalOp,normalOp,Function.update_of_ne (show j ≠ i from fun e => hi (by rw [e]; simp))]
  | bracket _ _ _ ih ik =>
    rw [join,join,ih (fun e => hi (Finset.mem_union_left _ e)),
      ik (fun e => hi (Finset.mem_union_right _ e))]

theorem LieFamily.bound [Fintype ι] (h : LieFamily u Λ Finset.univ P) (o : ι) :
    ∃ k, Bound o k (fun f => P f seed) :=
  h.connected.seed.bound o

#print axioms normal_connected
#print axioms LieFamily.connected
#print axioms LieFamily.bound
end ADM.Quantum.JetWard
