import SplitFlatExitWord

/-! # External projections of separated packets and removal of scalar counterterms -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
variable {n : ℕ}

private theorem other_product {x y : Cell n} (h : x ≠ y) (i j : I) :
    (Fock n).φ (x,(i,i),false) * (Fock n).φ (y,(j,j),false) =
      (Fock n).W [(x,(i,i),false),(y,(j,j),false)] := by
  rw [Family.W_two,Fock,W.system,Wave.Frame.family_C,Grid.C_other _ h,zero_smul,sub_zero]

private theorem gram_sub (v w : Repeat.State) :
    Grid.gram 1 (v-w) = Grid.gram 1 v - Grid.gram 1 w := by
  simp only [Grid.gram_unit,MvPolynomial.coeff_sub]

private theorem four_terms {b : ℝ} {a c d e : ℂ} (ha : ‖a‖ ≤ b) (hc : ‖c‖ ≤ b)
    (hd : ‖d‖ ≤ b) (he : ‖e‖ ≤ b) : ‖a-c-(d-e)‖ ≤ 4*b := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_sub_le a c,norm_sub_le d e]

theorem packet_external (v : Repeat.State) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 20 ≤ n → ∀ x : Cell n, ‖Grid.gram (packet x) v‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := vacuum_word_bound v 2
  refine ⟨4*C,by positivity,fun n hn x => ?_⟩
  rw [packet,Module.End.mul_apply,gram_test,gram_test]
  change ‖Grid.gram 1 ((test (jump x) * test x) v)‖ ≤ _
  simp only [test,sub_mul,mul_sub,other_product (different hn x).symm,LinearMap.sub_apply,gram_sub]
  exact four_terms (h _ _ le_rfl) (h _ _ le_rfl) (h _ _ le_rfl) (h _ _ le_rfl)

theorem packet_vacuum (hn : 20 ≤ n) (x : Cell n) : Grid.gram (packet x) 1 = 0 := by
  have h := packet_read x 1
  rw [Module.End.one_apply,mul_one,test_two,if_neg (different hn x)] at h
  exact h

theorem packet_sub_response (hn : 20 ≤ n) (x : Cell n) (d : ℝ) (c : ℂ) :
    Grid.gram (packet x) (displacedNormal n d 1 - c • (1 : Repeat.State)) =
      ((3 * d^2 * count n / (32 * mesh n ^ 2) : ℝ) : ℂ) := by
  rw [←Finite.realizes.inner,map_sub,map_smul,inner_sub_right,inner_smul_right,
    Finite.realizes.inner,Finite.realizes.inner,packet_vacuum hn,response_packet hn,
    mul_zero,sub_zero]

#print axioms packet_external
#print axioms packet_vacuum
#print axioms packet_sub_response
end ADM.Split.FlatPair
