import GowdyCrossADMEnergy

/-! # The ADM potential at variable scale and physical orbit area

The fixed-area formula uses only regularity. At variable area an explicit
residual records exactly where the time constraint enters.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Real Filter
open scoped Topology
open ArealCanonical (Q P boundary)
open ArealForm (u E)
set_option maxHeartbeats 1280000
set_option maxRecDepth 3000

def clock (l T : ℝ → ℝ) (f h g : ℝ → Field) (x b : ℝ) :=
  Scale.area (l b) (f b) (h b) (g b) (T b,x)

def endpoint (l T : ℝ → ℝ) (f g : ℝ → Field) (x b : ℝ) :=
  l b * g b (T b,x) + boundary (l b) (f b (T b,x))

variable {l T : ℝ → ℝ} {f h g : ℝ → Field} {ε a x dl dT df dh dg dr : ℝ}

theorem clock_eq (ht : 0 < T a) (hL : 0 < l a) (f h g : ℝ → Field) (x : ℝ) :
    clock l T f h g x a = l a * T a :=
  Scale.area_eq hL _ _ _ (T a,x) ht

theorem clock_deriv (ht : 0 < T a) (hL : 0 < l a)
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a) (f h g : ℝ → Field) (x : ℝ) :
    HasDerivAt (clock l T f h g x) (dl * T a + l a * dT) a := by
  apply HasDerivAt.congr_of_eventuallyEq (f := fun b => l b * T b)
  · exact hl.mul hT
  filter_upwards [hl.continuousAt.eventually (lt_mem_nhds hL),
    hT.continuousAt.eventually (lt_mem_nhds ht)] with b hb hb'
  exact clock_eq hb' hb f h g x

theorem physical (ε : ℝ) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hψ : Regular (h a)) (hγ : Regular (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hh : HasDerivAt (fun b => h b (T b,x)) dh a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a)
    (hr : HasDerivAt (clock l T f h g x) dr a) :
    pull ε l T f h g a x + ε * deriv (fun b => l b * g b (T b,x)) a =
      ε * l a * u (f a) (T a,x) * df + M ε (l a) (f a) (h a) (T a,x) * dh +
      ε * (g a (T a,x) + u (f a) (T a,x) - 2) * dl - ε * dt (g a) (T a,x) * dr := by
  have hv : HasDerivAt (fun b => l b * g b (T b,x)) (dl * g a (T a,x) + l a * dg) a :=
    hl.mul hg
  rw [pullback ε ht hL hφ hψ hγ hl hT hf hh hg,hv.deriv,M,E,
    hr.unique (clock_deriv ht hL hl hT f h g x)]
  dsimp
  ring

def charges (ε L : ℝ) (φ ψ γ : Field) (z : ℝ × ℝ) (dq dh dℓ : ℝ) :=
  P ε L (L*z.1) (φ z) (u φ z) * dq + M ε L φ ψ z * dh +
    logMomentum ε L (γ z) (φ z) (u φ z) * dℓ

def generator (ε L : ℝ) (φ ψ : Field) (z : ℝ × ℝ) :=
  ε * energy L (L*z.1) (Q (L*z.1) (φ z)) (P ε L (L*z.1) (φ z) (u φ z))
    (Q (L*z.1) (dx φ z)) (M ε L φ ψ z) (dx ψ z)

theorem normalized (hε : ε^2 = 1) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hψ : Regular (h a)) (hγ : Regular (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hh : HasDerivAt (fun b => h b (T b,x)) dh a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a)
    (hr : HasDerivAt (clock l T f h g x) dr a) :
    pull ε l T f h g a x + ε * deriv (endpoint l T f g x) a =
      charges ε (l a) (f a) (h a) (g a) (T a,x)
        (deriv (fun b => Q (clock l T f h g x b) (f b (T b,x))) a) dh
        (deriv (fun b => log (l b)) a) -
      (generator ε (l a) (f a) (h a) (T a,x) +
        ε * (dt (g a) (T a,x) - density (f a) (h a) (T a,x))) * dr := by
  have h₀ := physical ε ht hL hφ hψ hγ hl hT hf hh hg hr
  have hR : 0 < clock l T f h g x a := by rw [clock_eq ht hL]; exact mul_pos hL ht
  have h₁ := ArealCanonical.one_form hε hL hR hl hr hf (g a (T a,x))
    (u (f a) (T a,x)) (dx (f a) (T a,x))
  have he : ArealCanonical.E (l a) (l a*T a) (u (f a) (T a,x)) (dx (f a) (T a,x)) =
      Gowdy.energy (f a) (T a,x) := by
    rw [ArealCanonical.E,mul_div_cancel_left₀ _ hL.ne']
    exact ArealAction.density_eq _ (p := (T a,x)) ht
  rw [clock_eq ht hL,he] at h₁
  have hb : deriv (endpoint l T f g x) a =
      deriv (fun b => l b * g b (T b,x)) a +
      deriv (fun b => boundary (l b) (f b (T b,x))) a :=
    deriv_add (hl.mul hg).differentiableAt (ArealCanonical.boundary_hasDerivAt hl hf).differentiableAt
  have hlog : ∀ γ φ w, logMomentum ε (l a) γ φ w * (dl / l a) =
      ε * (γ+w-2+φ^2/4) * dl := by
    intro γ φ w
    unfold logMomentum
    field_simp
  rw [hb,charges,generator,energy,add_assoc (ArealCanonical.energy _ _ _ _ _),waves_eq (z := (T a,x)) hε hL ht,
    (hl.log hL.ne').deriv,hlog,density]
  dsimp only
  linear_combination h₀ + h₁

theorem fixed_area (hε : ε^2 = 1) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hψ : Regular (h a)) (hγ : Regular (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hh : HasDerivAt (fun b => h b (T b,x)) dh a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a)
    (hr : HasDerivAt (clock l T f h g x) 0 a) :
    pull ε l T f h g a x + ε * deriv (endpoint l T f g x) a =
      charges ε (l a) (f a) (h a) (g a) (T a,x)
        (deriv (fun b => Q (clock l T f h g x b) (f b (T b,x))) a) dh
        (deriv (fun b => log (l b)) a) := by
  rw [normalized hε ht hL hφ hψ hγ hl hT hf hh hg hr,mul_zero,sub_zero]

theorem action (hε : ε^2 = 1) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hψ : Regular (h a)) (hγ : Regular (g a))
    (he : Equations (f a) (h a) (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hh : HasDerivAt (fun b => h b (T b,x)) dh a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a)
    (hr : HasDerivAt (clock l T f h g x) dr a) :
    pull ε l T f h g a x + ε * deriv (endpoint l T f g x) a =
      charges ε (l a) (f a) (h a) (g a) (T a,x)
        (deriv (fun b => Q (clock l T f h g x b) (f b (T b,x))) a) dh
        (deriv (fun b => log (l b)) a) - generator ε (l a) (f a) (h a) (T a,x) * dr := by
  rw [normalized hε ht hL hφ hψ hγ hl hT hf hh hg hr,(he (T a,x) ht).2.2.1,
    sub_self,mul_zero,add_zero]

#print axioms clock
#print axioms endpoint
#print axioms clock_eq
#print axioms clock_deriv
#print axioms physical
#print axioms charges
#print axioms generator
#print axioms normalized
#print axioms fixed_area
#print axioms action
end ADM.Gowdy.Cross.Canonical
