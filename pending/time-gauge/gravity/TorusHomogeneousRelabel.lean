import TorusHomogeneousDiffeo

/-! # A single coordinate pullback cannot alias two different readings -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusMetric
variable {X Y : Vec R} {a : ℝ} {q p : Tensor R}

/-- A lift of the spatial relabeling preserving the torus lattice periods. -/
def relabel (X : Vec R) (x : Point) := x + fun i => eval x (X i)

theorem relabel_period (X : Vec R) (x : Point) (i : I) :
    relabel X (x + (2*Real.pi) • axis i) = relabel X x + (2*Real.pi) • axis i := by
  funext k
  simp only [relabel,Pi.add_apply,periodic (X k) i x]
  ring

def jacobian (X : Vec R) (x : Point) : Tensor ℝ :=
  fun i j => eval x ((delta + jac chart X : Tensor R) i j)

private theorem path_rule (X : Vec R) {z : ℝ → Point} {v : Point} (hz : HasDerivAt z v 0) :
    HasDerivAt (fun t => relabel X (z t)) (fun j => ∑ i, v i * jacobian X (z 0) i j) 0 := by
  rw [hasDerivAt_pi]
  intro j
  have hm := ((TorusSpace.smooth (X j)).differentiable (by simp) (z 0)).hasFDerivAt.comp_hasDerivAt
    0 hz
  have he : fderiv ℝ (fun y => eval y (X j)) (z 0) v =
      ∑ i, v i * eval (z 0) (chart.d i (X j)) := by
    have hv : v = ∑ i, v i • axis i := by
      funext k
      simp [Finset.sum_apply,axis]
    conv_lhs => rw [hv,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,d_eval]
  rw [he] at hm
  have h := (hasDerivAt_pi.mp hz j).add hm
  have H : (∑ i, v i * jacobian X (z 0) i j) =
      v j + ∑ i, v i * eval (z 0) (chart.d i (X j)) := by
    simp [jacobian,delta,jac,apply_ite,mul_add,Finset.sum_add_distrib]
  rw [H]
  exact h

/-- A right inverse on the covering space gives the correct differential law. -/
theorem jacobian_inverse (hi : Function.RightInverse (relabel Y) (relabel X)) (x : Point) :
    act (jacobian Y x) (jacobian X (relabel Y x)) = delta := by
  funext i
  have hd : HasDerivAt (fun t : ℝ => x + t • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  have h := path_rule X (path_rule Y hd)
  simp only [zero_smul,add_zero,hi _] at h
  have he := h.unique hd
  simpa [axis,act,delta,ite_mul] using he

def entries (q : Tensor R) (x : Point) : Tensor ℝ := fun i j => eval x (q i j)

theorem Pulls.inverse (h : Pulls X a q p) (ha : a ≠ 0)
    (hi : Function.RightInverse (relabel Y) (relabel X)) : Pulls Y a⁻¹ p q := by
  intro x
  have he : entries p (relabel Y x) =
      a • ADM.both (jacobian X (relabel Y x)) (entries q x) := by
    have he' : entries p (relabel Y x) = a • ADM.both (jacobian X (relabel Y x))
        (entries q (relabel X (relabel Y x))) :=
      funext fun i => funext fun j => h _ i j
    rwa [hi x] at he'
  have hp : entries q x = a⁻¹ • ADM.both (jacobian Y x) (entries p (relabel Y x)) := by
    rw [he,both_mul,both_cancel _ _ (jacobian_inverse hi x),inv_smul_smul₀ ha]
  exact fun i j => congrFun (congrFun hp i) j

/-- Any oriented scale and any smooth periodic displacement with a smooth
periodic right inverse. No second metric equation is required. -/
theorem Clock.no_relabel {ε p : ℝ} {γ : ℝ → State} {j : Fin 5}
    (h : Clock u j p ε γ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (-ε) ε)
    (ht₂ : t₂ ∈ Ioo (-ε) ε) (hne : t₁ ≠ t₂)
    (hi : Function.RightInverse (relabel Y) (relabel X)) (ha : 0 < a) :
    ¬Pulls X a (u.q (γ t₁)) (u.q (γ t₂)) :=
  fun hf => h.no_pullback ht₁ ht₂ hne X Y ha ⟨hf,hf.inverse ha.ne' hi⟩

#print axioms jacobian_inverse
#print axioms Pulls.inverse
#print axioms Clock.no_relabel

end ADM.Quantum.TorusAtlas.Homogeneous
