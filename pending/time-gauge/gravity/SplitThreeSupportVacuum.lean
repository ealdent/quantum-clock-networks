import SplitThreeSupportTwo

/-! # Off-center double commutators of the kinetic leading coefficient -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

attribute [local irreducible] SplitADM.kinetic SplitADM.potential H6 K8

private theorem product_left {α : Type} [Ring α] [Algebra ℂ α] (A B Y : α) :
    Repeat.act (A*B) Y = Repeat.act A Y * B + A * Repeat.act B Y := by
  rw [act_flip,act_mul,act_flip Y A,act_flip Y B]
  simp only [neg_mul,mul_neg,←neg_add,neg_neg]

private theorem product_zero (A B C D Y : End) (hAC : Repeat.act A C = 0)
    (hAD : Repeat.act A D = 0) (hBC : Repeat.act B C = 0) (hBD : Repeat.act B D = 0)
    {a b c d : ℂ}
    (ha : Repeat.act A (Repeat.act C Y) = a • (1:End))
    (hb : Repeat.act B (Repeat.act C Y) = b • (1:End))
    (hc : Repeat.act A (Repeat.act D Y) = c • (1:End))
    (hd : Repeat.act B (Repeat.act D Y) = d • (1:End))
    (h₁ : a * vacuum (B*D) = 0) (h₂ : b * vacuum (A*D) = 0)
    (h₃ : c * vacuum (C*B) = 0) (h₄ : d * vacuum (C*A) = 0) :
    vacuum (Repeat.act (A*B) (Repeat.act (C*D) Y)) = 0 := by
  rw [product_left C D,map_add,act_mul,act_mul]
  simp only [product_left A B,hAC,hAD,hBC,hBD,ha,hb,hc,hd,zero_mul,mul_zero,zero_add,
    add_zero,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,add_mul,mul_add,
    map_add,map_smul,smul_eq_mul,h₁,h₂,h₃,h₄]

private abbrev mom (x : Cell n) (i j : I) := tensor (Fock n) x true i j

private theorem commute (x z : Cell n) (i j k l : I) :
    Repeat.act (mom z i j) (mom x k l) = 0 := by
  have hh := W.quantum_law n Slot
  change CCR (symp n) (Fock n) at hh
  rw [act_flip]
  change -(Repeat.act (tensor (Fock n) x true k l)
    ((1/2:ℂ) • ((Fock n).φ (z,(i,j),true) + (Fock n).φ (z,(j,i),true)))) = 0
  rw [map_smul,map_add,act_flip _ ((Fock n).φ (z,(i,j),true)),
    act_flip _ ((Fock n).φ (z,(j,i),true)),flow_p hh,flow_p hh]
  simp

private theorem pair_zero (hn : 20 ≤ n) {x y : Cell n} (hxy : x ≠ y)
    (z : Cell n) (i j k l p q r s : I) :
    vacuum (Repeat.act (mom z i j * mom z k l) (Repeat.act (mom x p q * mom x r s) (H6 y))) = 0 := by
  obtain ⟨a,ha,ea⟩ := six_scalar hn hxy z i j p q
  obtain ⟨b,hb,eb⟩ := six_scalar hn hxy z k l p q
  obtain ⟨c,hc,ec⟩ := six_scalar hn hxy z i j r s
  obtain ⟨d,hd,ed⟩ := six_scalar hn hxy z k l r s
  refine product_zero (mom z i j) (mom z k l) (mom x p q) (mom x r s) (H6 y)
    (commute x z i j p q) (commute x z i j r s) (commute x z k l p q) (commute x z k l r s)
    (a:=a) (b:=b) (c:=c) (d:=d) ha hb hc hd ?_ ?_ ?_ ?_
  all_goals by_cases hh : z = x
  all_goals first | rw [ea hh,zero_mul] | rw [eb hh,zero_mul] | rw [ec hh,zero_mul]
                  | rw [ed hh,zero_mul] | simp [mom,vac_pp,hh,Ne.symm hh]

private theorem flat_zero (L : End →ₗ[ℂ] ℂ) (U : End) (x : Cell n)
    (h : ∀ i j k l, L (Repeat.act (mom x i j * mom x k l) U) = 0) :
    L (Repeat.act (K8 x) U) = 0 := by
  unfold mom at h
  rw [act_flip]
  simp only [K8,flatBlock,Block.wick_collect,Block.wick_plus,Block.wick_scale,
    map_sum,map_add,map_smul,map_neg,pair_action]
  simp only [act_flip U,map_neg,h,neg_zero,smul_zero,add_zero,sum_const_zero]

theorem six_off (hn : 20 ≤ n) {x y : Cell n} (hxy : x ≠ y) (z : Cell n) :
    vacuum (Repeat.act (K8 z) (Repeat.act (K8 x) (H6 y))) = 0 := by
  apply flat_zero vacuum _ z
  intro i j k l
  exact flat_zero (vacuum.comp (Repeat.act (mom z i j * mom z k l))) _ x
    (fun p q r s => pair_zero hn hxy z i j k l p q r s)

#print axioms six_off
end ADM.Split.Three
