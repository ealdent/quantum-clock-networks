import InverseNullGeometry

/-!
# Order propagation from the inverse density

If the state vanishes on the integrated inverse volume, the weighted
square kills every sufficiently negative density. Ordinary square
positivity then propagates this conclusion back through repeated squaring.
-/
noncomputable section
namespace ADM.Quantum.InverseNull
open TorusSpace Wheeler HJ Weight Weight.OrderTest
open Half (Low Pure)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1100000

private theorem affine (a b : ℂ) (h : ∀ t : ℝ, Nonneg (a + (t:ℂ)*b)) : b = 0 := by
  obtain ⟨x,_,hx⟩ := h 0
  obtain ⟨y,_,hy⟩ := h 1
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at hx
  simp only [Complex.ofReal_one,one_mul,hx] at hy
  have e : b = ((y-x:ℝ):ℂ) := by rw [Complex.ofReal_sub,← hy]; ring
  by_cases he : y-x = 0
  · rw [e,he,Complex.ofReal_zero]
  obtain ⟨r,hr,er⟩ := h (-(x+1)/(y-x))
  rw [hx,e,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_inj,
    div_mul_cancel₀ _ he] at er
  linarith

variable {G : L → Prop} {ℓ : domain G →ₗ[ℂ] ℂ} (ho : OrderPositive ℓ)
  {a : L} {d : ℝ}

include ho in
theorem weighted_zero (ha : G a) (hb : G ((a*a)*metric.v))
    (hw : G metric.w) (he : ℓ (label hw) = 0) : ℓ (label ha) = 0 := by
  refine affine (ℓ (label hb)) _ (fun t => ?_)
  have h := ho _ (weighted_test ha hb hw t)
  rwa [map_add,map_add,map_smul,map_smul,he,smul_zero,add_zero,smul_eq_mul] at h

include ho in
theorem square_null (ha : G a) (hb : G (a*a)) (he : ℓ (label hb) = 0) :
    ℓ (square (label ha)) = 0 := by
  obtain ⟨x,hx,ex⟩ := ho.squares (label ha)
  obtain ⟨y,hy,ey⟩ := ho _ (mean_square_test ha hb)
  rw [map_sub ℓ,he,ex,zero_sub,← Complex.ofReal_neg,Complex.ofReal_inj] at ey
  rw [ex,show x = 0 by linarith,Complex.ofReal_zero]

theorem of_square_null (h : SquarePositive ℓ) (ha : G a)
    (he : ℓ (square (label ha)) = 0) : ℓ (label ha) = 0 := by
  have k := h.radical he (unit G)
  rw [adj_label] at k
  have e : times (label ha) (unit G) = label ha := by
    apply OrderTest.ext
    intro z
    rw [times_val,unit_val,mul_one]
  rwa [e] at k

variable (hG : ∀ {b : L}, Low b → G b) (hw : ℓ (label (hG inverse_low)) = 0)
include ho hw

private theorem descend (n : ℕ) (h : Pure a d) (hd : d < 0)
    (hn : (2:ℝ)^n*d + 3/2 < 0) :
    ℓ (label (hG (show Low a from ⟨_,hd,h.toEigen⟩))) = 0 := by
  induction n generalizing a d with
  | zero =>
    rw [pow_zero,one_mul] at hn
    have hb : Low ((a*a)*metric.v) :=
      ⟨d+d+3/2, by linarith, ((h.mul h).mul Half.pure_volume).toEigen⟩
    exact weighted_zero ho _ (hG hb) _ hw
  | succ n ih =>
    have hb : Low (a*a) := ⟨d+d,by linarith,(h.mul h).toEigen⟩
    apply of_square_null ho.squares
    apply square_null ho _ (hG hb)
    apply ih (h.mul h) (by linarith)
    rw [pow_succ] at hn
    linarith

theorem pure_zero (h : Pure a d) (hd : d < 0) :
    ℓ (label (hG (show Low a from ⟨_,hd,h.toEigen⟩))) = 0 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((3/2:ℝ)/(-d)) (show (1:ℝ)<2 by norm_num)
  have he := (div_lt_iff₀ (neg_pos.mpr hd)).mp hn
  exact descend ho hG hw n h hd (by linarith)

theorem pure_null (h : Pure a d) (hd : d < 0) :
    ℓ (square (label (hG (show Low a from ⟨_,hd,h.toEigen⟩)))) = 0 := by
  have e := pure_zero ho hG hw (h.mul h) (add_neg hd hd)
  exact square_null ho _ (hG ⟨_,add_neg hd hd,(h.mul h).toEigen⟩) e

theorem low_null (ha : Low a) : ℓ (square (label (hG ha))) = 0 := by
  obtain ⟨b,c,hb,hc,he⟩ := ha.pure
  have e : label (hG ha) = label (hG (show Low b from ⟨c,hc,hb.toEigen⟩)) := Subtype.ext he
  rw [e]
  exact pure_null ho hG hw hb hc

theorem low_zero (ha : Low a) : ℓ (label (hG ha)) = 0 :=
  of_square_null ho.squares _ (low_null ho hG hw ha)

#print axioms weighted_zero
#print axioms square_null
#print axioms pure_zero
#print axioms pure_null
#print axioms low_null
#print axioms low_zero
end ADM.Quantum.InverseNull
