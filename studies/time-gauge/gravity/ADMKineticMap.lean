import ADMSymbol

/-! # Pointwise variation of the Einstein kinetic map

The momenta P and ρ and the lapse N remain fixed. A configuration
variation h=(δq,δφ) is given with the metric indices down. The map
depends on the metric through both index lowerings, the momentum
trace, the metric multiplying the trace, and the reciprocal volume.
-/
noncomputable section
namespace ADM.Symbol
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}
variable (g : Metric C) (N M : R) (h p q r : Field R)

def A : Field R := g.kineticMap N p.1 p.2

def K (P : Tensor R) : Tensor R :=
  both g.q P - (half R * pair g.q P) • g.q

def dK (H P : Tensor R) : Tensor R :=
  loweredChange g.q P H 0 - (half R * pair H P) • g.q - (half R * pair g.q P) • H

def dA : Field R :=
  let dw := g.dw (both g.b h.1)
  ((N * dw) • K g p.1 + (N * g.w) • dK g h.1 p.1, N * half R * dw * p.2)

theorem A_eq : A g N p = ((N*g.w) • K g p.1, N * half R * g.w * p.2) := rfl

theorem dw_eq (H : Tensor R) : g.dw (both g.b H) = -(half R * g.w * pair g.b H) := by
  rw [Metric.dw, pair_both _ _ _ g.sb, pair_comm H]
  rw [both_act, sym_transpose g.sb, ← act_assoc, g.inverse, delta_act]

/-- Direct dual-number evaluation of the kinetic tensor before
extracting the constant and first-order parts. -/
def AJet : Field (Jet R) :=
  let q := jetT g.q h.1
  let P := jetT p.1 0
  let w := (g.w, g.dw (both g.b h.1))
  let n := (N,0)
  let τ := jetPair q P
  let B := actJ q (actJ P (transpose q))
  (fun i j => n ⋆ w ⋆ (B i j - (half R, 0) ⋆ τ ⋆ q i j),
    n ⋆ (half R, 0) ⋆ w ⋆ (p.2,0))

theorem kinetic_derivative :
    AJet g N h p =
      (jetT (A g N p).1 (dA g N h p).1, ((A g N p).2, (dA g N h p).2)) := by
  simp only [AJet, lowered_eq, jetPair_eq, pair_zero, add_zero, A_eq, dA, K, dK]
  apply Prod.ext
  · ext i j <;> simp only [jetT, jetMul, Prod.fst_sub, Prod.snd_sub,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  · ext <;> simp only [jetMul]
    ring

theorem A_pair : contract p (A g N q) = contract q (A g N p) :=
  g.kinetic_pairing N p.1 q.1 p.2 q.2

theorem A_sym (hp : Sym p.1) : Sym (A g N p).1 := by
  intro i j
  simp only [A_eq, K, Pi.smul_apply, Pi.sub_apply, both_sym _ hp i j, g.sq i j]

theorem lowered_swap (H P Q : Tensor R) (hs : Sym H) :
    pair P (loweredChange g.q Q H 0) = pair Q (loweredChange g.q P H 0) := by
  have e (B D : Tensor R) (hb : Sym B) (hd : Sym D) :
      pair P (act B (act Q (transpose D))) = pair Q (act B (act P (transpose D))) := by
    rw [pair_act, sym_transpose hb, pair_act_right, transpose_transpose, pair_comm,
      act_assoc]
    rw [sym_transpose hd]
  simp only [loweredChange, zero_act, zero_add, pair_add]
  rw [e H g.q hs g.sq, e g.q H g.sq hs]

theorem dA_pair (hs : Sym h.1) :
    contract p (dA g N h q) = contract q (dA g N h p) := by
  simp only [contract, dA, K, dK, pair_add, pair_mul, pair_sub]
  rw [lowered_swap g h.1 p.1 q.1 hs, pair_both _ _ _ g.sq, pair_comm p.1 g.q,
    pair_comm p.1 h.1, pair_comm q.1 g.q, pair_comm q.1 h.1]
  ring

theorem dA_sym (hs : Sym h.1) (hp : Sym p.1) : Sym (dA g N h p).1 := by
  have e : transpose (loweredChange g.q p.1 h.1 0) = loweredChange g.q p.1 h.1 0 := by
    simp only [loweredChange, zero_act, zero_add, transpose_add, transpose_act, act_assoc,
      transpose_transpose, sym_transpose hp]
    rw [add_comm]
  have f : transpose (dA g N h p).1 = (dA g N h p).1 := by
    simp only [dA, K, dK, transpose_add, transpose_sub, transpose_scale, e,
      sym_transpose g.sq, sym_transpose hs, sym_transpose (both_sym g.q hp)]
  exact fun i j => congrFun (congrFun f j) i

theorem A_add : A g N (p+q) = A g N p + A g N q := by
  apply Prod.ext
  · ext i j
    simp only [A_eq, K, both_add, pair_add, Prod.fst_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul]
    ring
  · simp only [A_eq, Prod.snd_add, mul_add]

theorem A_smul (s : R) : A g N (s • p) = s • A g N p := by
  apply Prod.ext
  · ext i j
    simp only [A_eq, K, both_mul, pair_mul, Prod.smul_fst, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · simp only [A_eq, Prod.smul_snd, smul_eq_mul]
    ring

def ALinear : Field R →ₗ[R] Field R where
  toFun := A g N
  map_add' := A_add g N
  map_smul' s a := A_smul g N a s

theorem dA_add : dA g N (h+r) p = dA g N h p + dA g N r p := by
  apply Prod.ext
  · ext i j
    simp only [dA, dK, dw_eq, loweredChange, Prod.fst_add, zero_act, zero_add, add_act, act_add,
      transpose_add, pair_add, add_pair, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  · simp only [dA, dw_eq, Prod.snd_add, Prod.fst_add, pair_add]
    ring

theorem dA_smul (s : R) : dA g N (s • h) p = s • dA g N h p := by
  apply Prod.ext
  · ext i j
    simp only [dA, dK, dw_eq, loweredChange, Prod.smul_fst, zero_act, zero_add, scale_act,
      act_scale, transpose_scale, pair_mul, scale_pair, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul]
    ring
  · simp only [dA, dw_eq, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, pair_mul]
    ring

theorem dA_add_right : dA g N h (p+q) = dA g N h p + dA g N h q := by
  apply Prod.ext
  · ext i j
    simp only [dA, dK, K, loweredChange, Prod.fst_add, zero_act, zero_add, add_act, act_add,
      both_add, pair_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  · simp only [dA, Prod.snd_add, mul_add]

theorem dA_smul_right (s : R) : dA g N h (s • p) = s • dA g N h p := by
  apply Prod.ext
  · ext i j
    simp only [dA, dK, K, loweredChange, Prod.smul_fst, zero_act, zero_add, scale_act,
      act_scale, both_mul, pair_mul, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  · simp only [dA, Prod.smul_snd, smul_eq_mul]
    ring

def dALinear : Field R →ₗ[R] Field R →ₗ[R] Field R :=
  LinearMap.mk₂ R (dA g N)
    (fun x y z => dA_add g N x z y)
    (fun s x y => dA_smul g N x y s)
    (dA_add_right g N)
    (fun s x y => dA_smul_right g N x y s)

theorem A_lapse : A g N p = N • A g 1 p := by
  apply Prod.ext
  · simp only [A_eq, Prod.smul_fst, one_mul, mul_smul]
  · simp only [A_eq, Prod.smul_snd, smul_eq_mul]
    ring

theorem dA_lapse : dA g N h p = N • dA g 1 h p := by
  apply Prod.ext
  · simp only [dA, Prod.smul_fst, one_mul, mul_smul, smul_add]
  · simp only [dA, Prod.smul_snd, smul_eq_mul]
    ring

/-- A stronger uncontracted ultralocality identity. -/
theorem ultralocal_map :
    dA g M (A g N r) q = dA g N (A g M r) q := by
  rw [A_lapse g N, A_lapse g M, dA_smul, dA_smul, dA_lapse g M, dA_lapse g N]
  exact smul_comm _ _ _

theorem ultralocal :
    contract p (dA g M (A g N r) q) = contract p (dA g N (A g M r) q) := by
  rw [ultralocal_map]

#print axioms kinetic_derivative
#print axioms dA_pair
#print axioms dA_sym
#print axioms ALinear
#print axioms dALinear
#print axioms ultralocal_map
#print axioms ultralocal

end ADM.Symbol
