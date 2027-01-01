import SplitStretchLine

/-! # The induced smooth torus pullback and its inverse -/

noncomputable section
namespace ADM.Split.Finite.GNS.Stretch
open Real TorusSpace
open scoped ContDiff
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3000

variable {a : ℝ}

private def firstCoord (q : ℝ → ℝ) (x : Point) : Point :=
  fun i => if i = 0 then q (x 0) else x i

private theorem first_smooth {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (firstCoord q) := by
  rw [contDiff_pi]
  intro i
  by_cases h : i = 0
  · subst i
    exact hq.comp (contDiff_apply ℝ ℝ 0)
  simp only [firstCoord,if_neg h]
  exact contDiff_apply ℝ ℝ i

private theorem first_period {q : ℝ → ℝ} (hq : ∀ t, q (t + 2*π) = q t + 2*π)
    (i : Fin 3) (x : Point) :
    firstCoord q (x + (2*π) • axis i) = firstCoord q x + (2*π) • axis i := by
  funext j
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = 0 <;> simp [firstCoord,axis,hi,hq]
  simp [firstCoord,hj]

private theorem first_inverse {q r : ℝ → ℝ} (h : ∀ t, q (r t) = t) (x : Point) :
    firstCoord q (firstCoord r x) = x := by
  funext j
  by_cases hj : j = 0 <;> simp [firstCoord,hj,h]

def φ (a : ℝ) : Point → Point := firstCoord (θ a)
def ψ (ha : |a| < 1) : Point → Point := firstCoord (inv ha)

theorem φ_apply (a : ℝ) (x : Point) :
    φ a x = ![x 0 + a * sin (x 0),x 1,x 2] := by
  funext i
  fin_cases i <;> simp [φ,firstCoord,θ]

theorem φ_smooth (a : ℝ) : ContDiff ℝ ∞ (φ a) := first_smooth (θ_smooth a)
theorem ψ_smooth (ha : |a| < 1) : ContDiff ℝ ∞ (ψ ha) := first_smooth (inv_smooth ha)

theorem φ_period (a : ℝ) (i : Fin 3) (x : Point) :
    φ a (x + (2*π) • axis i) = φ a x + (2*π) • axis i :=
  first_period (θ_period a) i x

theorem ψ_period (ha : |a| < 1) (i : Fin 3) (x : Point) :
    ψ ha (x + (2*π) • axis i) = ψ ha x + (2*π) • axis i :=
  first_period (inv_period ha) i x

theorem φ_ψ (ha : |a| < 1) (x : Point) : φ a (ψ ha x) = x :=
  first_inverse (θ_inv ha) x

theorem ψ_φ (ha : |a| < 1) (x : Point) : ψ ha (φ a x) = x :=
  first_inverse (inv_θ ha) x

theorem φ_zero (x : Point) : φ 0 x = x := by
  funext i
  by_cases h : i = 0 <;> simp [φ,firstCoord,θ,h]

theorem isotopy (a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Point => φ (p.1 * a) p.2) := by
  rw [contDiff_pi]
  intro i
  have h (j : Fin 3) : ContDiff ℝ ∞ (fun p : ℝ × Point => p.2 j) :=
    (contDiff_apply ℝ ℝ j).comp contDiff_snd
  by_cases hi : i = 0
  · subst i
    exact (h 0).add ((contDiff_fst.mul contDiff_const).mul (h 0).sin)
  simp only [φ,firstCoord,if_neg hi]
  exact h i

private def pull (q : Point → Point) (hq : ContDiff ℝ ∞ q)
    (hp : ∀ i x, q (x + (2*π) • axis i) = q x + (2*π) • axis i) (f : R) : R :=
  ⟨fun x => eval (q x) f,(smooth f).comp hq,by
    intro i x
    dsimp only
    rw [hp]
    exact periodic f i _⟩

def σ (ha : |a| < 1) : R ≃+* R where
  toFun := pull (φ a) (φ_smooth a) (φ_period a)
  invFun := pull (ψ ha) (ψ_smooth ha) (ψ_period ha)
  left_inv f := by
    apply eval_ext
    intro x
    change eval (φ a (ψ ha x)) f = _
    rw [φ_ψ]
  right_inv f := by
    apply eval_ext
    intro x
    change eval (ψ ha (φ a x)) f = _
    rw [ψ_φ]
  map_mul' f g := by
    apply eval_ext
    intro x
    rw [map_mul (eval x)]
    exact map_mul (eval (φ a x)) f g
  map_add' f g := by
    apply eval_ext
    intro x
    rw [map_add (eval x)]
    exact map_add (eval (φ a x)) f g

theorem σ_eval (ha : |a| < 1) (f : R) (x : Point) :
    eval x (σ ha f) = eval (φ a x) f := rfl

theorem σ_symm_eval (ha : |a| < 1) (f : R) (x : Point) :
    eval x ((σ ha).symm f) = eval (ψ ha x) f := rfl

theorem σ_smul (ha : |a| < 1) (r : ℝ) (f : R) :
    σ ha (r • f) = r • σ ha f := by
  apply eval_ext
  intro x
  rw [σ_eval,map_smul,map_smul,σ_eval]

#print axioms φ
#print axioms ψ
#print axioms φ_apply
#print axioms φ_smooth
#print axioms ψ_smooth
#print axioms φ_period
#print axioms ψ_period
#print axioms φ_ψ
#print axioms ψ_φ
#print axioms φ_zero
#print axioms isotopy
#print axioms σ
#print axioms σ_eval
#print axioms σ_symm_eval
#print axioms σ_smul

end ADM.Split.Finite.GNS.Stretch
