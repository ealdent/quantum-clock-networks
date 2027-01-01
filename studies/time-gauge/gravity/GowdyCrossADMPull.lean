import GowdyCrossADMShape

/-! # Pulling back the ADM potential along arbitrary paths of slices

The three field variations are total derivatives at the moving time.
All nine metric components are differentiated. The two off-diagonal
entries together give the coefficient of the ψ variation.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Real
open ArealForm (q u E)
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000

def direction (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) (α β ζ σ : ℝ) :=
  tangent (q L φ γ p 0) (q L φ γ p 1) (q L φ γ p 2) (ψ p) α β ζ σ

/-- Momentum conjugate to ψ before multiplying by the oriented scale εL. -/
def v (φ ψ : Field) (p : ℝ × ℝ) := exp (2*φ p) / p.1 * dt ψ p

variable {l T : ℝ → ℝ} {f h g : ℝ → Field} {a x dl dT df dh dg : ℝ}
  {φ ψ γ : Field} {L : ℝ} {p : ℝ × ℝ}

theorem spatial_deriv (ht : 0 < T a) (hL : 0 < l a)
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hh : HasDerivAt (fun b => h b (T b,x)) dh a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) (i j : I) :
    HasDerivAt (fun b => spatial (l b) (f b) (h b) (g b) (T b,x) i j)
      (direction (l a) (f a) (h a) (g a) (T a,x)
        (dl/l a + (dg-df)) (dl/l a + (2*dT/T a-df)) (dl/l a + df) dh i j) a := by
  let A (k : I) (b : ℝ) := q (l b) (f b) (g b) (T b,x) k
  have hq (k : I) :
      HasDerivAt (A k) (A k a * (dl/l a + ![dg-df,2*dT/T a-df,df] k)) a :=
    ArealAction.diagonal_deriv ht hL hl hT hf hg k
  simp only [spatial_shape]
  exact shape_deriv (hq 0) (hq 1) (hq 2) hh i j

theorem variation_eq (ht : 0 < T a) (hL : 0 < l a)
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hh : HasDerivAt (fun b => h b (T b,x)) dh a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) :
    variation l T f h g a x =
      direction (l a) (f a) (h a) (g a) (T a,x)
        (dl/l a + (dg-df)) (dl/l a + (2*dT/T a-df)) (dl/l a + df) dh := by
  funext i j
  exact (spatial_deriv ht hL hl hT hf hh hg i j).deriv

theorem velocity_eq (hL : 0 < L) (hφ : Regular φ) (hψ : Regular ψ)
    (hγ : Regular γ) (hp : 0 < p.1) :
    velocity L φ ψ γ p = direction L φ ψ γ p
      (dt γ p - dt φ p) (2/p.1 - dt φ p) (dt φ p) (dt ψ p) := by
  have he := variation_eq (l := fun _ => L) (T := fun t => t)
    (f := fun _ => φ) (h := fun _ => ψ) (g := fun _ => γ) (a := p.1) (x := p.2)
    hp hL (hasDerivAt_const p.1 L) (hasDerivAt_id' p.1)
    (hφ.t p hp) (hψ.t p hp) (hγ.t p hp)
  simpa only [zero_div,zero_add,mul_one] using he

theorem momentum_direction (ε : ℝ) (hL : 0 < L) (hφ : Regular φ) (hψ : Regular ψ)
    (hγ : Regular γ) (hp : 0 < p.1) (α β ζ σ : ℝ) :
    pair (momentum ε L φ ψ γ p) (direction L φ ψ γ p α β ζ σ) =
      ε * L * (-α - E γ p / 2 * β + (u φ p - E γ p/2 - 1) * ζ + v φ ψ p * σ) := by
  have hq := ArealForm.q_pos hL φ γ hp
  have hw : q L φ γ p 2 / q L φ γ p 1 = weight φ p := by
    rw [weight_eq]
    exact mul_div_mul_left _ _ hL.ne'
  rw [momentum_pair ε hL φ ψ γ hp]
  rw [velocity_eq hL hφ hψ hγ hp,reciprocal_shape,direction,direction,
    pair_tangent (hq 0) (hq 1) (hq 2),trace_tangent (hq 0) (hq 1) (hq 2),
    trace_tangent (hq 0) (hq 1) (hq 2),hw]
  unfold E u v weight
  field_simp
  ring

/-- The full ADM contraction, before adding any exact derivative. -/
theorem pullback (ε : ℝ) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hψ : Regular (h a)) (hγ : Regular (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hh : HasDerivAt (fun b => h b (T b,x)) dh a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) :
    pull ε l T f h g a x =
      ε * l a * (u (f a) (T a,x) * df + v (f a) (h a) (T a,x) * dh - dg) +
      ε * (u (f a) (T a,x) - 2 - E (g a) (T a,x)) * dl -
      ε * l a * dt (g a) (T a,x) * dT := by
  rw [pull,variation_eq ht hL hl hT hf hh hg,
    momentum_direction (p := (T a,x)) ε hL hφ hψ hγ ht,E]
  dsimp
  field_simp
  ring

theorem pull_compare (ε : ℝ) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hψ : Regular (h a)) (hγ : Regular (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hh : HasDerivAt (fun b => h b (T b,x)) dh a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) :
    pull ε l T f h g a x = ArealAction.pull ε l T f g a x +
      ε * l a * exp (2 * f a (T a,x)) / T a * dt (h a) (T a,x) * dh := by
  rw [pullback ε ht hL hφ hψ hγ hl hT hf hh hg,
    ArealAction.pullback ε ht hL hφ hγ hl hT hf hg,v]
  dsimp
  ring

#print axioms direction
#print axioms v
#print axioms spatial_deriv
#print axioms variation_eq
#print axioms velocity_eq
#print axioms momentum_direction
#print axioms pullback
#print axioms pull_compare

end ADM.Gowdy.Cross.Canonical
