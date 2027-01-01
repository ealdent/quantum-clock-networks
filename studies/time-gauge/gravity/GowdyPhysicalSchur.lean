import GowdyPhysicalSchurPair

/-! # Irreducibility before taking the residual fixed Hilbert space

Independent Weyl displacement of the cosine and sine harmonic at
every site determines the ambient implementing unitary up to one
phase. Individual displacements need not preserve physical states. -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Weyl Position₂
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 200000

section Bounded
variable (A : Sector →L[ℂ] Sector)
  (hc : ∀ i z x, A (Local i z x) = Local i z (A x))

include hc in
theorem coefficient (f g : Word h) (i : ℕ) :
    ⟪ket f,A (ket g)⟫_ℂ =
      ⟪ket (fill f i h.val),A (ket (fill g i h.val))⟫_ℂ * ⟪f.val i,g.val i⟫_ℂ := by
  have he (x y : H₂) : ⟪slot f i x,A (slot g i y)⟫_ℂ =
      ⟪vacuum₂,block f g i A vacuum₂⟫_ℂ * ⟪x,y⟫_ℂ := by
    rw [← inner_block,schur_pair _ (fun z => block_commutes f g i A (W₂ z) (hc i z)) y,
      inner_smul_right]
  have hv := he h.val h.val
  rw [slot_apply,slot_apply,vacuum_inner,mul_one] at hv
  rw [hv,← he,slot_self,slot_self]

include hc in
theorem scalar_words (f g : Word h) :
    ⟪ket f,A (ket g)⟫_ℂ = ⟪vacuumKet,A vacuumKet⟫_ℂ * ⟪ket f,ket g⟫_ℂ := by
  have aux (n : ℕ) (a b : Word h) (ha : ∀ i ≥ n, a.val i = h.val)
      (hb : ∀ i ≥ n, b.val i = h.val) :
      ⟪ket a,A (ket b)⟫_ℂ = ⟪vacuumKet,A vacuumKet⟫_ℂ * ⟪ket a,ket b⟫_ℂ := by
    induction n generalizing a b with
    | zero =>
      rw [inner_ket a b ha hb,Finset.range_zero,Finset.prod_empty,mul_one]
      have he (v : Word h) (hv : ∀ i ≥ 0, v.val i = h.val) : ket v = vacuumKet :=
        congrArg ket (Subtype.ext (funext fun i => hv i (Nat.zero_le i)))
      rw [he a ha,he b hb]
    | succ n ih =>
      have hf (v : Word h) (hv : ∀ i ≥ n+1, v.val i = h.val) :
          ∀ i ≥ n, (fill v n h.val).val i = h.val := by
        intro i hi
        rcases hi.eq_or_lt with rfl|hlt
        · simp [fill]
        · simp [fill,hlt.ne',hv i hlt]
      have he := inner_fill a b n (a.val n) (b.val n)
      rw [fill_self,fill_self] at he
      rw [coefficient A hc a b n,ih _ _ (hf a ha) (hf b hb),he,mul_assoc]
  exact aux (max (level f) (level g)) f g
    (fun i hi => after_level f i ((le_max_left _ _).trans hi))
    (fun i hi => after_level g i ((le_max_right _ _).trans hi))

include hc in
theorem schur (x : Sector) : A x = ⟪vacuumKet,A vacuumKet⟫_ℂ • x := by
  let c := ⟪vacuumKet,A vacuumKet⟫_ℂ
  refine Product.induction (P := fun v => A v = c • v) x
    (isClosed_eq A.continuous (continuous_const.smul continuous_id)) ?_ (by simp) ?_ ?_
  · intro g
    refine ext_ket fun f => ?_
    rw [inner_smul_right]
    exact scalar_words A hc f g
  · intro a b ha hb
    rw [map_add,ha,hb,smul_add]
  · intro z a ha
    rw [map_smul,ha,smul_comm]
end Bounded

theorem unique_phase {m : ℕ → UV.Step} {A B : Op Sector}
    (ha : Covariant m A) (hb : Covariant m B) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, A x = c • B x := by
  let T := A.trans B.symm
  have ht (i z x) : T (Local i z x) = Local i z (T x) := by
    apply B.injective
    simp only [T,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
      ha i z x,hb i z (B.symm (A x))]
  let c := ⟪vacuumKet,T vacuumKet⟫_ℂ
  have he (x : Sector) : T x = c • x := schur T.toLinearIsometry.toContinuousLinearMap ht x
  have hn := congrArg norm (he vacuumKet)
  rw [T.norm_map,norm_smul,unit,mul_one] at hn
  refine ⟨c,hn.symm,fun x => ?_⟩
  simpa only [T,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
    map_smul] using congrArg B (he x)

theorem evolution_phase (s t : Time) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, evolution s t x = c • transport s t x :=
  unique_phase (covariant s t) (transport_covariant s t)

#print axioms schur
#print axioms unique_phase
#print axioms evolution_phase
end ADM.Gowdy.Physical
