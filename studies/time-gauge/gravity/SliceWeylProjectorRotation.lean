import SliceWeylProjectorSum

/-! # The real Fourier curl and a normalized TT pair in every real direction -/
noncomputable section
namespace ADM.Slice.Tidal.Projector
open Quantum
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {k : Vec ℝ} {A B : Tensor ℝ}


/-- Real matrix taking `v` to `k × v`. There is no Fourier factor of i in this matrix. -/
def J (k : Vec ℝ) : Tensor ℝ :=
  ![![0,-k 2,k 1], ![k 2,0,-k 0], ![-k 1,k 0,0]]

def curl (k : Vec ℝ) (A : Tensor ℝ) : Tensor ℝ :=
  fun i j => ∑ a, J k i a * A a j

theorem J_radial (k : Vec ℝ) (i : I) : ∑ a, J k i a * k a = 0 := by
  fin_cases i <;> simp [J,Fin.sum_univ_three] <;> ring

theorem J_zero (i j : I) : J 0 i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [J]

theorem J_skew (k : Vec ℝ) (i j : I) : J k i j = -J k j i := by
  fin_cases i <;> fin_cases j <;> simp [J]

theorem curl_eq (k : Vec ℝ) (A : Tensor ℝ) (i j : I) :
    curl k A i j = ![k 1 * A 2 j - k 2 * A 1 j,
                     k 2 * A 0 j - k 0 * A 2 j,
                     k 0 * A 1 j - k 1 * A 0 j] i := by
  fin_cases i <;> simp [curl,J,Fin.sum_univ_three] <;> ring

theorem curl_lattice (p : LatticeTT.Lattice) (A : Tensor ℝ) :
    curl (fun i => (p i : ℝ)) A = LatticeTT.turn p A := by
  funext i j
  exact curl_eq _ _ _ _

theorem curl_transverse (k : Vec ℝ) (A : Tensor ℝ) (j : I) :
    ∑ i, k i * curl k A i j = 0 := by
  simp [curl_eq,Fin.sum_univ_three]
  ring

theorem curl_trace (k : Vec ℝ) (hs : Sym A) : diag (curl k A) = 0 := by
  simp [curl_eq,diag,Fin.sum_univ_three,hs 0 1,hs 0 2,hs 1 2]

theorem curl_sym (h : TT k A) : Sym (curl k A) := by
  have hs := h.1
  have ht := h.2.1
  have h₀ := h.2.2 0
  have h₁ := h.2.2 1
  have h₂ := h.2.2 2
  simp only [diag,Fin.sum_univ_three,hs 0 1,hs 0 2,hs 1 2] at ht h₀ h₁ h₂
  have e₀ : curl k A 1 2 = curl k A 2 1 := by
    simp [curl_eq,hs 0 1,hs 0 2]
    linear_combination h₀ - k 0 * ht
  have e₁ : curl k A 2 0 = curl k A 0 2 := by
    simp [curl_eq,hs 1 2]
    linear_combination h₁ - k 1 * ht
  have e₂ : curl k A 0 1 = curl k A 1 0 := by
    simp [curl_eq]
    linear_combination h₂ - k 2 * ht
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact e₀ | exact e₀.symm | exact e₁ | exact e₁.symm | exact e₂ | exact e₂.symm

theorem TT.curl (h : TT k A) : TT k (Projector.curl k A) :=
  ⟨curl_sym h,curl_trace k h.1,curl_transverse k A⟩

theorem curl_twice (h : TT k A) : curl k (curl k A) = -(sq k) • A := by
  funext i j
  have e : curl k (curl k A) i j = k i * (∑ a, k a * A a j) - sq k * A i j := by
    fin_cases i <;> simp [curl_eq,sq,Fin.sum_univ_three] <;> ring
  rw [e,h.2.2 j,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem curl_skew (k : Vec ℝ) (A B : Tensor ℝ) :
    pair (curl k A) B = -pair A (curl k B) := by
  simp [pair,curl_eq,Fin.sum_univ_three]
  ring

theorem curl_norm (h : TT k A) :
    pair (curl k A) (curl k A) = sq k * pair A A := by
  rw [curl_skew,curl_twice h,pair_mul,neg_mul,neg_neg]

theorem curl_orthogonal (k : Vec ℝ) (A : Tensor ℝ) : pair A (curl k A) = 0 := by
  have e := curl_skew k A A
  rw [pair_comm] at e
  linarith

theorem orthogonal_pair (hk : k ≠ 0) (h : TT k A) (hn : pair A A = 2) :
    Ortho k A ((Real.sqrt (sq k))⁻¹ • curl k A) := by
  refine ⟨h,h.curl.scale _,hn,?_,?_⟩
  · have hp := sq_pos hk
    have hr := Real.sq_sqrt hp.le
    have hs := Real.sqrt_pos.mpr hp
    rw [pair_mul,pair_comm,pair_mul,curl_norm h,hn]
    field_simp
    nlinarith
  · rw [pair_mul,curl_orthogonal,mul_zero]

/-- Existence requires no choice of coordinates adapted to the wave vector. -/
theorem exists_pair (hk : k ≠ 0) : ∃ A B : Tensor ℝ, Ortho k A B := by
  have hrow : ∃ i j, piTT k i j ≠ 0 := by
    by_contra! hn
    have h := piTT_trace hk
    simp [hn] at h
  obtain ⟨i,j,hij⟩ := hrow
  let X := piTT k i j
  let c := Real.sqrt (2 / pair X X)
  have hpos : 0 < pair X X := LatticeTT.norm_positive hij
  have hc : c ^ 2 = 2 / pair X X := Real.sq_sqrt (by positivity)
  have hs : pair (c • X) (c • X) = 2 := by
    rw [pair_mul,pair_comm,pair_mul,← mul_assoc,← pow_two,hc,div_mul_cancel₀ _ hpos.ne']
  exact ⟨_,_,orthogonal_pair hk ((piTT_tt hk i j).scale c) hs⟩

#print axioms curl_lattice
#print axioms TT.curl
#print axioms curl_twice
#print axioms exists_pair
end ADM.Slice.Tidal.Projector
