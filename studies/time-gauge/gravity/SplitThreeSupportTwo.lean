import SplitThreeSupportJet
import SplitThreeTrans
import SplitCost

/-! # Two momentum derivatives of a sixth normal coefficient

A monomial reaching a different site comes from the potential. It has
at most eight letters and reaches that site at most once. After six
trace derivatives, at most two letters remain on such a monomial. -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

attribute [local irreducible] SplitADM.kinetic SplitADM.potential
variable {x y z : Cell n} {l r : List (Addr n Slot)} {a : Addr n Slot}

private def shortAt (x : Cell n) (d : ℕ) (l : List (Addr n Slot)) :=
  many x l = 0 ∨ (many x l ≤ 1 ∧ l.length ≤ d)

private theorem cut_count (x : Cell n) (hr : (a,r) ∈ cuts l) :
    many x l = many x r + (if a.1 = x then 1 else 0) := by
  obtain ⟨p,s,rfl,rfl⟩ := cut_iff.mp hr
  rw [many_append,many_append]
  by_cases h : a.1 = x <;> simp [many,h,add_assoc]

private theorem short_cut {d : ℕ} (hl : shortAt x d l) (hr : (a,r) ∈ cuts l) :
    shortAt x (d-1) r := by
  have h := cut_count x hr
  have ht := (cut_info hr).2.1
  unfold shortAt at hl ⊢
  omega

private theorem short_after (hn : 20 ≤ n) (hxy : x ≠ y) (d : ℕ) :
    ((traced (diagStep n))^[d] (expand n (.add kinetic potential) y)).On
      (shortAt x (8-d)) := by
  induction d with
  | zero =>
    rw [Function.iterate_zero_apply,expand]
    apply Block.On.plus
    · refine Block.On.mono (fit_kinetic y) ?_
      intro l hl
      exact Or.inl (many_zero fun b hb => (hl b hb).trans_ne hxy.symm)
    intro i hi hc
    exact Or.inr ⟨((fit_normal hn).curvature y i hi hc).few x hxy,
      Cost.potential_degree y i hi⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply',←Nat.sub_sub]
    exact traced_on ih fun _ hl _ _ hr _ => short_cut hl hr

private theorem unique_hit (hn : 20 ≤ n) (hxy : x ≠ y) {v : Raw n}
    (hv : ∀ b, v b ≠ 0 → b.1 = x) :
    (traced v (jetBlock 6 (expand n (.add kinetic potential) y))).On
      (fun l => many x l = 0 ∧ l.length ≤ 1) := by
  unfold jetBlock
  refine traced_on (v:=v) (Block.On.scale _ (short_after hn hxy 6)) ?_
  intro l hl a r hr ha
  have h := cut_count x hr
  rw [if_pos (hv a ha)] at h
  have ht := (cut_info hr).2.1
  unfold shortAt at hl
  omega

private theorem double_hit (hn : 20 ≤ n) (hxy : x ≠ y) {v w : Raw n}
    (hv : ∀ b, v b ≠ 0 → b.1 = x) (hw : ∀ b, w b ≠ 0 → b.1 = z) :
    (traced w (traced v (jetBlock 6 (expand n (.add kinetic potential) y)))).On
      (fun l => l = [] ∧ z ≠ x) := by
  refine traced_on (v:=w) (unique_hit hn hxy hv) ?_
  intro l hl a r hr ha
  refine ⟨List.length_eq_zero_iff.mp (by have := (cut_info hr).2.1; omega),?_⟩
  intro he
  have h := many_hit (cut_info hr).1
  rw [hw a ha,he,hl.1] at h
  exact Nat.not_succ_le_zero _ h

private theorem constant_wick {P : Chart n Slot} {J : Prop}
    (hp : P.On fun l => l = [] ∧ J) :
    ∃ c : ℂ, P.wick (Fock n) = c • (1 : End) ∧ (¬J → c = 0) := by
  refine ⟨∑ i ∈ P.terms, (P.c i:ℂ),?_,?_⟩
  · rw [Block.wick,Finset.sum_smul]
    apply sum_congr rfl
    intro i hi
    by_cases hc : P.c i = 0
    · simp only [hc,Complex.ofReal_zero,zero_smul]
    rw [(hp i hi hc).1,Family.W_nil]
  intro hj
  apply sum_eq_zero
  intro i hi
  rw [show P.c i = 0 from by_contra fun hc => hj (hp i hi hc).2,Complex.ofReal_zero]

private def impulse (x : Cell n) (i j : I) : Raw n :=
  fun b => (1/2:ℝ) * (symp n (x,(i,j),true) b + symp n (x,(j,i),true) b)

private theorem impulse_site (i j : I) (b : Addr n Slot) (hb : impulse x i j b ≠ 0) :
    b.1 = x := by
  by_contra h
  simp [impulse,symp,Ne.symm h] at hb

private theorem momentum_varies (x : Cell n) (i j : I) :
    Varies (Fock n) (tensor (Fock n) x true i j) (impulse x i j) := by
  intro b
  rw [tensor,act_flip,map_smul,map_add,act_flip ((Fock n).φ b),act_flip ((Fock n).φ b),
    ←neg_add,smul_neg,neg_neg,varies_raw,varies_raw,←add_smul,smul_smul]
  simp only [impulse,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]

/-- Off the center the two derivatives leave just a scalar. Two hits at
the same off-center site vanish. -/
theorem six_scalar (hn : 20 ≤ n) (hxy : x ≠ y) (z : Cell n) (i j k l : I) :
    ∃ c : ℂ, Repeat.act (tensor (Fock n) z true i j)
      (Repeat.act (tensor (Fock n) x true k l) (H6 y)) = c • (1 : End) ∧
      (z = x → c = 0) := by
  rw [H6,localJet,(momentum_varies x k l).wick,(momentum_varies z i j).wick]
  obtain ⟨c,hc,h⟩ := constant_wick
    (double_hit hn hxy (impulse_site k l) (impulse_site (x:=z) i j))
  exact ⟨c,hc,fun he => h (not_not.mpr he)⟩

#print axioms six_scalar
end ADM.Split.Three
