import GowdyFockCriterion

/-! # The local Weyl algebra acts irreducibly on the reference sector

The result controls the ambiguity in phases even among transformations
that were never postulated to have a mode-by-mode construction. -/
noncomputable section
namespace ADM.Gowdy.Fock
open Weyl Product Position
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

variable (A : Sector →L[ℂ] Sector) (hc : ∀ i q p x, A (Local i q p x) = Local i q p (A x))

include hc in
theorem scalar_block (f g : Word h) (i : ℕ) :
    ⟪ket f,A (ket g)⟫_ℂ =
      ⟪ket (fill f i h.val), A (ket (fill g i h.val))⟫_ℂ * ⟪f.val i,g.val i⟫_ℂ := by
  obtain ⟨z,hz⟩ := schur_bounded (block f g i A)
    (fun q p => block_commutes f g i A (W q p) (hc i q p))
  have hs (x y : H) : ⟪slot f i x,A (slot g i y)⟫_ℂ = z * ⟪x,y⟫_ℂ := by
    rw [← inner_block,hz,inner_smul_right]
  have he := hs h.val h.val
  rw [slot_apply,slot_apply,vacuum_inner,mul_one] at he
  rw [he,← hs,slot_self,slot_self]

include hc in
theorem scalar_words (f g : Word h) :
    ⟪ket f,A (ket g)⟫_ℂ = ⟪vacuumKet,A vacuumKet⟫_ℂ * ⟪ket f,ket g⟫_ℂ := by
  suffices aux : ∀ n : ℕ, ∀ f g : Word h, (∀ i ≥ n, f.val i = h.val) →
      (∀ i ≥ n, g.val i = h.val) →
      ⟪ket f,A (ket g)⟫_ℂ = ⟪vacuumKet,A vacuumKet⟫_ℂ * ⟪ket f,ket g⟫_ℂ by
    exact aux (max (level f) (level g)) f g
      (fun i hi => after_level f i ((le_max_left _ _).trans hi))
      (fun i hi => after_level g i ((le_max_right _ _).trans hi))
  intro n
  induction n with
  | zero =>
    intro f g hf hg
    have hf' : f = reference h := Subtype.ext (funext fun i => hf i (Nat.zero_le i))
    have hg' : g = reference h := Subtype.ext (funext fun i => hg i (Nat.zero_le i))
    rw [inner_ket f g hf hg,Finset.range_zero,Finset.prod_empty,mul_one,hf',hg']
    rfl
  | succ n ih =>
    intro f g hf hg
    have hh (w : Word h) (hw : ∀ i ≥ n+1, w.val i = h.val) :
        ∀ i ≥ n, (fill w n h.val).val i = h.val := by
      intro i hi
      rcases hi.eq_or_lt with rfl|hlt
      · simp [fill]
      · simp [fill,hlt.ne',hw i hlt]
    have hx := inner_fill f g n (f.val n) (g.val n)
    rw [fill_self,fill_self] at hx
    rw [scalar_block A hc f g n,ih _ _ (hh f hf) (hh g hg),hx,mul_assoc]

include hc in
theorem schur : ∀ x : Sector, A x = ⟪vacuumKet,A vacuumKet⟫_ℂ • x := by
  intro x
  let c := ⟪vacuumKet,A vacuumKet⟫_ℂ
  refine Product.induction (P := fun x => A x = c • x) x
    (isClosed_eq A.continuous (continuous_const.smul continuous_id)) ?_ (by simp) ?_ ?_
  · intro g
    refine ext_ket fun f => ?_
    rw [inner_smul_right,scalar_words A hc]
  · intro a b ha hb
    rw [map_add,ha,hb,smul_add]
  · intro z a ha
    rw [map_smul,ha,smul_comm]

theorem phase {m : ℕ → UV.Step} {R S : Op Sector} (hr : Covariant m R) (hs : Covariant m S) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : Sector, R x = c • S x := by
  let B := R.trans S.symm
  have hb (i q p x) : B (Local i q p x) = Local i q p (B x) := by
    apply S.injective
    simp only [B,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
      hr i q p x,hs i q p (S.symm (R x))]
  let c := ⟪vacuumKet,B vacuumKet⟫_ℂ
  have he (x) : B x = c • x := Fock.schur B.toLinearIsometry.toContinuousLinearMap hb x
  have hn := congrArg norm (he vacuumKet)
  rw [B.norm_map,norm_smul,unit,mul_one] at hn
  refine ⟨c,hn.symm,fun x => ?_⟩
  have hi := congrArg S (he x)
  simpa only [B,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
    map_smul] using hi

#print axioms scalar_words
#print axioms schur
#print axioms phase
end ADM.Gowdy.Fock
