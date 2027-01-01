import GowdyVolumeUVModeHamiltonian

/-! # Conjugate transposes of the coefficient matrices

These statements refer to matrix entries. They do not require an
operator with a specified Hilbert domain. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Mode
open Complex (I)
open scoped ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def basis (q : ℕ × ℕ) : Series := fun p => if p = q then 1 else 0

def Adj (T S : Op) : Prop := ∀ p q, conj (T (basis q) p) = S (basis p) q

theorem Adj.symm {T S : Op} (h : Adj T S) : Adj S T := by
  intro p q
  rw [← h,starRingEnd_apply,starRingEnd_apply,star_star]

theorem Adj.add {T S U V : Op} (h : Adj T S) (g : Adj U V) : Adj (T+U) (S+V) := by
  intro p q
  simp only [LinearMap.add_apply,Pi.add_apply,map_add,h p q,g p q]

theorem Adj.sub {T S U V : Op} (h : Adj T S) (g : Adj U V) : Adj (T-U) (S-V) := by
  intro p q
  simp only [LinearMap.sub_apply,Pi.sub_apply,map_sub,h p q,g p q]

theorem Adj.smul {T S : Op} (h : Adj T S) (c : ℂ) : Adj (c • T) (conj c • S) := by
  intro p q
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,map_mul,h p q]

theorem root_real (i : ℕ) : conj (root i) = root i := Complex.conj_ofReal _

theorem scale_real : conj scale = scale := by rw [scale,map_inv₀,Complex.conj_ofReal]

theorem bp_adj : Adj bp bpStar := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  cases k with
  | zero => simp [bp_apply,bpStar_apply,basis,root_zero]
  | succ k =>
    by_cases h : i = k
    · subst k
      by_cases e : j = l
      · subst l
        simp [bp_apply,bpStar_apply,basis,root_real]
      · simp [bp_apply,bpStar_apply,basis,e,Ne.symm e]
    · simp [bp_apply,bpStar_apply,basis,h,Ne.symm h]

theorem bm_adj : Adj bm bmStar := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  cases l with
  | zero => simp [bm_apply,bmStar_apply,basis,root_zero]
  | succ l =>
    by_cases h : j = l
    · subst l
      by_cases e : i = k
      · subst k
        simp [bm_apply,bmStar_apply,basis,root_real]
      · simp [bm_apply,bmStar_apply,basis,e,Ne.symm e]
    · simp [bm_apply,bmStar_apply,basis,h,Ne.symm h]

theorem aCos_adj : Adj aCos aCosStar := by
  simpa only [scale_real] using (bp_adj.add bm_adj).smul scale

theorem aSin_adj : Adj aSin aSinStar := by
  simpa only [map_mul,Complex.conj_I,scale_real] using (bp_adj.sub bm_adj).smul (I*scale)

theorem Q_adj {a ad : Op} (h : Adj a ad) : Adj (Q a ad) (Q a ad) := by
  simpa only [scale_real,add_comm ad a] using (h.add h.symm).smul scale

theorem P_adj {a ad : Op} (h : Adj a ad) : Adj (P a ad) (P a ad) := by
  have he := (h.sub h.symm).smul (-I*scale)
  rwa [map_mul,map_neg,Complex.conj_I,neg_neg,scale_real,← neg_sub a ad,smul_neg,
    ← neg_smul,← neg_mul] at he

private theorem pair_adj : Adj (bp*bm) (bpStar*bmStar) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [Module.End.mul_apply,bp_apply,bm_apply,bpStar_apply,bmStar_apply]
  cases k with
  | zero => simp [basis,root_zero]
  | succ k =>
    cases l with
    | zero => simp [basis,root_zero]
    | succ l =>
      by_cases hi : i = k
      · subst k
        by_cases hj : j = l
        · subst l
          simp [basis,root_real]
        · simp [basis,hj,Ne.symm hj]
      · simp [basis,hi,Ne.symm hi]

private theorem numbers_adj : Adj (Np+Nm) (Np+Nm) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  by_cases h : (i,j) = (k,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [Np_apply,Nm_apply,basis]
  · simp [Np_apply,Nm_apply,basis,h,Ne.symm h]

theorem H_adj (k : ℝ) (n : ℕ) (b : ℝ) : Adj (H k n b) (H k n b) := by
  rw [H_eq]
  have hh := (numbers_adj.smul ((omega k n:ℂ)*(Real.exp b:ℂ)/2)).add
    ((pair_adj.symm.sub pair_adj).smul (I/2))
  have he : (-I/2) • (bp*bm - bpStar*bmStar) = (I/2) • (bpStar*bmStar - bp*bm) := by
    apply LinearMap.ext
    intro x
    funext p
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rwa [map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,map_ofNat,
    map_div₀,Complex.conj_I,map_ofNat,he] at hh

#print axioms basis
#print axioms Adj
#print axioms Adj.symm
#print axioms Adj.add
#print axioms Adj.sub
#print axioms Adj.smul
#print axioms root_real
#print axioms scale_real
#print axioms bp_adj
#print axioms bm_adj
#print axioms aCos_adj
#print axioms aSin_adj
#print axioms Q_adj
#print axioms P_adj
#print axioms H_adj

end ADM.Gowdy.VolumeUV.Mode
