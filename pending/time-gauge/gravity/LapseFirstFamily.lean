import LapseFirstAxis

/-! # A covariant family has no local freedom on its volume support -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {l m : R} (P : Patch l m)

variable {x : Torus.State μ F} {S : Set R} {w : ℝ}

def Stable (S : Set R) (w : ℝ) : Prop :=
  ∀ f ∈ S, ∀ X, Half.rate w X f ∈ S

def Tested (x : Torus.State μ F) (d : Cap.Density Ω) (S : Set R) :=
  ∀ f ∈ S, ∀ g ∈ S, Supported x d f g

omit [InnerProductSpace ℂ F] in
theorem ring_test (i : Fin 3) (h : Supported x d (cs i) (sn i)) :
    ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂Cap.ν, d.v z y = 0 := by
  filter_upwards [h] with z hz hx
  filter_upwards [hz hx] with y hy
  by_contra he
  have he' : eval (Cap.loc y) (wedge i (cs i) (sn i)) = 0 := hy he i
  rw [rotation,map_one] at he'
  exact one_ne_zero he'

omit [InnerProductSpace ℂ F] in
theorem scalar_local (hs : Stable S 0) (ht : Tested x d S)
    {f : R} (hf : f ∈ S) (i : Fin 3) :
    ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂Cap.ν, d.v z y ≠ 0 → Cap.sample (chart.d i f) y = 0 := by
  have aux (a : R) : a * chart.d i f ∈ S := by
    simpa only [axis_rate,zero_smul,add_zero] using hs _ hf (axis i a)
  filter_upwards [ht _ (aux (cs i)) _ (aux (sn i))] with z hz hx
  filter_upwards [hz hx] with y hy hd
  have he : eval (Cap.loc y) (wedge i (cs i * chart.d i f) (sn i * chart.d i f)) = 0 := hy hd i
  rw [product,rotation,mul_one,map_pow] at he
  exact sq_eq_zero_iff.mp he

omit [InnerProductSpace ℂ F] in
theorem weight_local (hs : Stable S w) (ht : Tested x d S) (hw : w ≠ 0)
    {f : R} (hf : f ∈ S) :
    ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂Cap.ν, d.v z y ≠ 0 → Cap.sample f y = 0 := by
  have ht' (a : R) := ht f hf _ (hs f hf (axis 0 a))
  filter_upwards [ht' (cs 0),ht' (sn 0),ht' 1] with z hc hs' h₁ hx
  filter_upwards [hc hx,hs' hx,h₁ hx] with y hC hS hI hd
  simp only [Cap.sample] at hC hS hI
  have hh := congrArg (eval (Cap.loc y)) (dilation w 0 f)
  rw [map_sub,map_add,map_mul,map_mul (eval _) (sn 0),wedge,wedge,wedge,
      hC hd 0,hS hd 0,hI hd 0,mul_zero,mul_zero,add_zero,sub_zero,
      map_neg,map_smul,map_pow,smul_eq_mul] at hh
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (neg_eq_zero.mp hh.symm)).resolve_left hw)

omit [InnerProductSpace ℂ F] in
theorem full (hx : x ≠ 0)
    (hp : ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂Cap.ν, d.v z y ≠ 0)
    {p : R} (h : ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂Cap.ν, d.v z y ≠ 0 → Cap.sample p y = 0) :
    p = 0 := by
  by_contra he
  apply hx
  apply Lp.ext
  filter_upwards [hp,h,Lp.coeFn_zero F 2 μ] with z hz ha h₀
  rw [h₀,Pi.zero_apply]
  by_contra hv
  have hh : ∀ᵐ y ∂Cap.ν, Cap.sample (p*p) y = 0 := by
    filter_upwards [hz hv,ha hv] with y hy hg
    have hu : eval (Cap.loc y) p = 0 := hg hy
    rw [Cap.sample,map_mul,hu,zero_mul]
  exact he (avg_square p (by rw [← Cap.sample_avg]; exact integral_eq_zero_of_ae hh))

omit [InnerProductSpace ℂ F] in
theorem rigid (hx : x ≠ 0)
    (hp : ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂Cap.ν, d.v z y ≠ 0)
    (hs : Stable S w) (ht : Tested x d S) {f : R} (hf : f ∈ S) :
    (w = 0 ∧ f = algebraMap ℝ R (avg f)) ∨ f = 0 := by
  by_cases hw : w = 0
  · subst w
    exact Or.inl ⟨rfl,scalar_of_d_zero _ (fun i => full hx hp (scalar_local hs ht hf i))⟩
  exact Or.inr (full hx hp (weight_local hs ht hw hf))

#print axioms ring_test
#print axioms scalar_local
#print axioms weight_local
#print axioms full
#print axioms rigid

end ADM.LapseShell.First
