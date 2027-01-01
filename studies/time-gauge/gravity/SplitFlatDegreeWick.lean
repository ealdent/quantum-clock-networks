import SplitFlatDegreeBase

/-! # Affine change of variables in the full Wick recursion -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
variable {ι κ A : Type} {n k K : ℕ} {P : Block ι}
variable [Ring A] [Algebra ℂ A]

/-- Apply a linear combination of words to any word-valued rule. -/
private def combine (P : Block ι) : (List ι → A) →ₗ[ℂ] A where
  toFun f := ∑ i ∈ P.terms, (P.c i:ℂ) • f (P.w i)
  map_add' f g := by simp only [Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem combine_mul (P : Block ι) (b : A) (f : List ι → A) :
    combine P (fun l => b * f l) = b * combine P f := by
  simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,mul_smul_comm]

private theorem combine_nil (z : ι → ℝ) (d : ℝ) (f : List ι → A) :
    combine (affineWord z d []) f = f [] := by
  simp [affineWord,combine,Block.atom]

private theorem combine_cons (z : ι → ℝ) (d : ℝ) (a : ι) (l : List ι) (f : List ι → A) :
    combine (affineWord z d (a::l)) f =
      (z a:ℂ) • combine (affineWord z d l) f +
      (d:ℂ) • combine (affineWord z d l) (fun r => f (a::r)) := by
  simp only [affineWord,combine,LinearMap.coe_mk,AddHom.coe_mk,Block.plus,Block.scale,prefixBlock,
    Finset.sum_disjSum,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul,mul_smul,Finset.smul_sum]

/-- Selecting a contracted slot forces that letter to be retained, hence
one factor of the amplitude. The remaining slots expand independently. -/
private theorem combine_contract (z : ι → ℝ) (d : ℝ) (C : ι → ℂ) (l : List ι) (f : List ι → A) :
    combine (affineWord z d l) (SplitWick.contract C f) =
      (d:ℂ) • SplitWick.contract C (fun r => combine (affineWord z d r) f) l := by
  induction l generalizing f with
  | nil => rw [combine_nil,contract_nil,contract_nil,smul_zero]
  | cons a l ih =>
    have he : (fun r => SplitWick.contract C f (a::r)) = C a • f + SplitWick.contract C (fun r => f (a::r)) :=
      funext fun r => contract_cons C f r a
    rw [combine_cons,ih,he,map_add,map_smul,ih,contract_cons]
    simp only [combine_cons,contract_add,contract_smul,smul_add]
    rw [smul_comm (z a:ℂ) (d:ℂ)]
    abel

private theorem combine_head (z : ι → ℝ) (d : ℝ) (a : ι) (l : List ι) (F : Family ι A) :
    combine (affineWord z d (a::l)) F.W =
      ((z a:ℂ) • (1:A) + (d:ℂ) • F.φ a) * combine (affineWord z d l) F.W -
      (d:ℂ)^2 • SplitWick.contract (F.C a) (fun r => combine (affineWord z d r) F.W) l := by
  have he : (fun r => F.W (a::r)) = (fun r => F.φ a * F.W r) - SplitWick.contract (F.C a) F.W :=
    funext fun r => F.W_cons a r
  rw [combine_cons,he,map_sub,combine_mul,combine_contract,smul_sub,add_mul,
    smul_mul_assoc,one_mul,smul_mul_assoc,pow_two,mul_smul]
  abel

theorem affine_word_wick (F : Family (Addr n κ) A) (z : Config n κ) (d : ℝ)
    (l : List (Addr n κ)) :
    (Semi.displaced F z d).W l = (affineWord z d l).wick F := by
  suffices ∀ m : ℕ, ∀ l : List (Addr n κ), l.length ≤ m →
      (Semi.displaced F z d).W l = combine (affineWord z d l) F.W from this _ l le_rfl
  intro m
  induction m with
  | zero =>
    intro r hr
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr),combine_nil,
      Family.W_nil,Family.W_nil]
  | succ m ih =>
    rintro (_ | ⟨a,r⟩) hr
    · rw [combine_nil,Family.W_nil,Family.W_nil]
    have ht := Nat.le_of_succ_le_succ hr
    rw [Family.W_cons,Semi.displaced_φ,ih r ht,combine_head]
    apply congrArg
    rw [SplitWick.contract,SplitWick.contract,←slots_smul]
    apply slots_congr
    intro b u hu
    rw [Semi.displaced_C,mul_smul,ih u ((cut_info hu).2.1.le.trans ht)]

theorem affine_wick (F : Family (Addr n κ) A) (z : Config n κ) (d : ℝ) (P : Chart n κ) :
    P.wick (Semi.displaced F z d) = (affineBlock z d P).wick F := by
  rw [Block.wick,affineBlock,Block.wick_collect]
  exact sum_congr rfl fun i _ => by rw [Block.wick_scale,affine_word_wick]

#print axioms affine_word_wick
#print axioms affine_wick
end ADM.Split.FlatPair
