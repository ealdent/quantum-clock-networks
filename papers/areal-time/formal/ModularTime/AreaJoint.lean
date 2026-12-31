import ModularTime.AreaLower
import ModularTime.AreaGeometry

/-! Pure radial doublets with momentum phases. A single pair of product
preparations controls every admissible path of a sequential experiment. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset Pair
set_option maxHeartbeats 850000
variable {r s b c z w u v d n x y h δ : ℝ}

def shear (u : ℝ) := u^3/(8*(1+u^2/4))

theorem shear_secant (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ shear v - shear u ∧ shear v - shear u ≤ 3*(v^2-u^2)/16 := by
  have hv := hu.trans huv
  let A := 1+u^2/4
  let B := 1+v^2/4
  have ha : 1 ≤ A := by unfold A; nlinarith
  have hb : 1 ≤ B := by unfold B; nlinarith
  have ha0 : 0 < A := by linarith
  have hb0 : 0 < B := by linarith
  have hau : u ≤ A := by unfold A; nlinarith [sq_nonneg (u-2)]
  have hbv : v ≤ B := by unfold B; nlinarith [sq_nonneg (v-2)]
  have he : shear v - shear u = (v-u)*(v^2+u*v+u^2+u^2*v^2/4)/(8*A*B) := by
    change v^3/(8*B)-u^3/(8*A) = _
    field_simp
    unfold A B
    ring
  rw [he]
  have hnn := sub_nonneg.mpr huv
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 8*A*B)).mpr ?_⟩
  have h₁ : v^2*A ≤ v*A*B := by nlinarith only [mul_le_mul_of_nonneg_left hbv (mul_nonneg hv ha0.le)]
  have h₂ : u^2*B ≤ u*A*B := by nlinarith only [mul_le_mul_of_nonneg_left hau (mul_nonneg hu hb0.le)]
  have h₃ : u*v ≤ u*A*B := by
    calc
      _ ≤ u*B := by gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hu hb0.le)]
  have h₄ : u*v ≤ v*A*B := by
    calc
      _ ≤ A*v := by gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hv ha0.le)]
  have ht : v^2+u*v+u^2+u^2*v^2/4 ≤ 3/2*(v+u)*A*B := by
    have H : v^2*A+u^2*B = v^2+u^2+u^2*v^2/2 := by unfold A B;ring
    linarith only [h₁,h₂,h₃,h₄,H,sq_nonneg (u*v),show (u*v)^2=u^2*v^2 by ring]
  linarith only [mul_le_mul_of_nonneg_left ht hnn]

theorem wkb_gap (hh : 0 ≤ h) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y-x ≤ δ/2) :
    (freq h y-freq h x)^2+(shear (√y*h)-shear (√x*h))^2 ≤ (δ*h^2)^2/64 := by
  obtain ⟨a,b⟩ := gap h hx hxy
  obtain ⟨c,d⟩ := shear_secant (u:=√x*h) (v:=√y*h) (by positivity) (by gcongr)
  rw [mul_pow,mul_pow,Real.sq_sqrt (hx.trans hxy),Real.sq_sqrt hx] at d
  have h₁ : freq h y-freq h x ≤ δ*h^2/16 :=
    b.trans (by linarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg h)])
  have h₂ : shear (√y*h)-shear (√x*h) ≤ 3*(δ*h^2)/32 :=
    d.trans (by linarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg h)])
  nlinarith only [pow_le_pow_left₀ a h₁ 2,pow_le_pow_left₀ c h₂ 2,sq_nonneg (δ*h^2)]

/-- Squared overlap, including the phase induced by a different momentum shear. -/
def overlap (r b s c : ℝ) := 4*r*s / ((r+s)^2+(b-c)^2)

theorem overlap_bounds (hr : 1 ≤ r) (hs : 1 ≤ s) (b c : ℝ) :
    overlap r b s c ∈ Set.Icc (0:ℝ) 1 ∧
    1-overlap r b s c ≤ ((s-r)^2+(c-b)^2)/4 := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have he : 1-overlap r b s c = ((s-r)^2+(c-b)^2)/((r+s)^2+(b-c)^2) := by
    unfold overlap; field_simp; ring
  refine ⟨⟨by unfold overlap; positivity, sub_nonneg.mp ?_⟩,?_⟩
  · rw [he]; positivity
  · rw [he]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by nlinarith [show 2 ≤ r+s by linarith,sq_nonneg (b-c)])

theorem interpolate (hr : 1 ≤ r) (hs : 1 ≤ s) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (hgap : (s-r)^2+(c-b)^2 ≤ u^2/64) :
    ∃ z w : ℝ, 1 ≤ z ∧
      (Cov.ref s c).loss (Cov.ref z w) ≤ (d*n*(u/(1+d*n)))^2/64 ∧
      overlap r b z w ∈ Set.Icc (0:ℝ) 1 ∧ 1-overlap r b z w ≤ (u/(1+d*n))^2/256 := by
  let a := 1+d*n
  let z := (s+d*n*r)/a
  let w := (c+d*n*b)/a
  have ha : 0 < a := by unfold a; positivity
  have hz : 1 ≤ z := (one_le_div ha).mpr (by
    unfold a; linarith only [hs,mul_le_mul_of_nonneg_left hr (mul_nonneg hd hn)])
  have h₁ : (s-z)^2+(c-w)^2 = (d*n/a)^2*((s-r)^2+(c-b)^2) := by
    unfold z w;field_simp;unfold a;ring
  have h₂ : (z-r)^2+(w-b)^2 = ((s-r)^2+(c-b)^2)/a^2 := by
    unfold z w;field_simp;unfold a;ring
  obtain ⟨hi,hj⟩ := overlap_bounds hr hz b w
  refine ⟨z,w,hz,?_,hi,hj.trans ?_⟩
  · rw [Cov.ref_gap (by linarith) (by linarith)]
    refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hs hz)).trans ?_
    rw [h₁]
    refine (mul_le_mul_of_nonneg_left hgap (sq_nonneg _)).trans_eq ?_
    simp only [div_pow,mul_pow];unfold a;ring
  · rw [h₂,div_pow]
    exact (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hgap (sq_nonneg a)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by unfold a;ring)


theorem joint_pair {ι : Type*} [Fintype ι] {m T E : ℝ} {r b s c n a d u : ι → ℝ}
    (hr : ∀ i, 1 ≤ r i) (hs : ∀ i, 1 ≤ s i)
    (hg : ∀ i, (s i-r i)^2+(c i-b i)^2 ≤ (u i)^2/64)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 ≤ d i) (hE : ∀ i, a i*d i = E)
    (hE0 : 0 ≤ E) (hn : n ∈ feasible m T)
    (hmax : IsMaxOn (value d u) (feasible m T) n) (hval : value d u n ≤ 1) :
    ∃ z w : ι → ℝ, (∀ i, 1 ≤ z i ∧ overlap (r i) (b i) (z i) (w i) ∈ Set.Icc (0:ℝ) 1) ∧
      (∑ i, a i * (Cov.ref (s i) (c i)).loss (Cov.ref (z i) (w i))) ≤ E/64 ∧
      ∀ t ∈ feasible m T,
        (∑ i, t i * (1-overlap (r i) (b i) (z i) (w i))) ≤ 1/256 := by
  have hn0 (i : ι) : 0 ≤ n i := hn.1.1 i
  choose z w hz hw hf hfd using (fun i =>
    interpolate (hr i) (hs i) (hd i) (hn0 i) (hg i))
  have hboth (t : ι → ℝ) (ht : t ∈ feasible m T) :
      (∑ i, d i*(weight d u n i)^2) + (∑ i, t i*(residual d u n i)^2) ≤ 1 :=
    (certificate hd hn hmax ht).trans hval
  refine ⟨z,w,fun i => ⟨hz i,hf i⟩,?_,?_⟩
  · have hle : (∑ i, d i*(weight d u n i)^2) ≤ 1 := by
      have hnn := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hn0 i)
        (sq_nonneg (residual d u n i)))
      linarith only [hboth n hn, hnn]
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hE0 hle) (by norm_num : (0:ℝ) ≤ 64))
    rw [mul_sum,sum_div]
    apply sum_le_sum
    intro i _
    refine (mul_le_mul_of_nonneg_left (hw i) (ha i).le).trans_eq ?_
    rw [← hE i]; unfold weight residual;ring
  · intro t ht
    refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hfd i)
      (show 0 ≤ t i from ht.1.1 i))).trans ?_
    simp_rw [← mul_div_assoc,← sum_div]
    have hnn := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hd i) (sq_nonneg (weight d u n i)))
    exact div_le_div_of_nonneg_right (by
      change (∑ i, t i*(residual d u n i)^2) ≤ 1
      linarith only [hboth t ht,hnn]) (by norm_num)

end ModularTime.Gowdy.Design
