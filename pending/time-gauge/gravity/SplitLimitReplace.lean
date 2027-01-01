import SplitLimitExtract

/-!
Replacing a subtree by an independently discretized continuum identity.
A polynomial identity can be tested on short affine rays through a single
base field. The conclusion concerns classical brackets of the grid symbols.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {ι κ : Type}

/-- Forget the displacement and choose unit radii. -/
def Expr.erase : Expr ι → Expr ι
  | .coeff f => .coeff f
  | .field i => .field i
  | .add p q => .add p.erase q.erase
  | .sub p q => .sub p.erase q.erase
  | .mul p q => .mul p.erase q.erase
  | .step (.move _) p => p.erase
  | .step (.diff i _ b) p | .step (.edge i _ b) p => .step (.diff i (Radius.fixed 1 (by decide)) b) p.erase

theorem Expr.value_erase (e : Expr ι) (x : ι → R) :
    e.erase.value torusModel x = e.value torusModel x := by
  induction e with
  | coeff _ | field _ => rfl
  | add _ _ h k => rw [erase, value, h, k]; rfl
  | sub _ _ h k => rw [erase, value, h, k]; rfl
  | mul _ _ h k => rw [erase, value, h, k]; rfl
  | step o _ h =>
    cases o with
    | move _ => exact h
    | diff _ _ _ | edge _ _ _ => rw [erase, value, h]; rfl

def Tree.erase : Tree κ → Tree κ
  | .leaf e => .leaf e.erase
  | .fork l r => .fork l.erase r.erase

namespace Tree

variable [Fintype κ] [DecidableEq κ] {s t u v : Tree κ}

theorem fork_congr (h : s.continuum = t.continuum) (k : u.continuum = v.continuum) :
    (fork s u).continuum = (fork t v).continuum := by
  rw [continuum, continuum, h, k]

theorem continuum_erase (t : Tree κ) : t.erase.continuum = t.continuum := by
  induction t with
  | leaf e =>
    funext x
    exact congrArg avg (e.value_erase x)
  | fork _ _ h k => exact fork_congr h k

/-- The radius of agreement may depend on the direction. -/
theorem continuum_of_rays (x : κ × Bool → R)
    (h : ∀ d : κ × Bool → R, ∀ᶠ a : ℝ in 𝓝 0,
      s.continuum (fun j => x j + a • d j) = t.continuum (fun j => x j + a • d j)) :
    s.continuum = t.continuum := by
  funext y
  let d : κ × Bool → R := fun j => y j - x j
  let V : Unit → κ × Bool → R := fun _ => d
  obtain ⟨_,P,_,hp⟩ := s.probe_polys x V
  obtain ⟨_,Q,_,hq⟩ := t.probe_polys x V
  have e : P = Q := by
    apply real_poly_ext_near
    have he : Tendsto (fun z : Unit → ℝ => z ()) (𝓝 0) (𝓝 0) :=
      (continuous_apply ()).continuousAt
    filter_upwards [he.eventually (h d)] with z hz
    rw [hp, hq]
    have hv : probe x V z = fun j => x j + z () • d j := by
      funext j
      rw [probe, Fintype.sum_unique]
    rw [hv]
    exact hz
  have hy : probe x V (fun _ => 1) = y := by
    funext j
    simp only [probe, Fintype.sum_unique, V, d, one_smul]
    abel
  rw [← hy, ← hp, ← hq, e]

theorem grid_gap (h : s.continuum = t.continuum) (x : κ × Bool → R) :
    Tendsto (fun n => s.grid n (restrict n x) - t.grid n (restrict n x)) atTop (𝓝 0) := by
  simpa only [h, sub_self] using (s.limit x).sub (t.limit x)

theorem coord_gap (h : s.continuum = t.continuum) (x : κ × Bool → R)
    (j : κ × Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Site n,
      |count n * (coord (s.grid n) (a,j) (restrict n x) -
        coord (t.grid n) (a,j) (restrict n x))| < ε := by
  have hs := s.coord_limit (X := fun _ => x) (fun b => Jets.const (x b)) j (half_pos hε)
  have ht := t.coord_limit (X := fun _ => x) (fun b => Jets.const (x b)) j (half_pos hε)
  rw [h] at hs
  filter_upwards [hs, ht] with n hn kn
  intro a
  rw [mul_sub, abs_lt]
  constructor <;> linarith [(abs_lt.mp (hn a)).1, (abs_lt.mp (hn a)).2,
    (abs_lt.mp (kn a)).1, (abs_lt.mp (kn a)).2]

theorem extraction_gap {σ α W : Type} [Fintype σ]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] {l : Filter α} {m : α → ℕ}
    (h : s.continuum = t.continuum) (x : κ × Bool → R) (V : σ → κ × Bool → R)
    (hm : Tendsto m l atTop) {P Q : α → MvPolynomial σ ℝ}
    (hP : ∀ᶠ n in l, ∀ z, MvPolynomial.eval z (P n) =
      s.grid (m n) (restrict (m n) (probe x V z)))
    (hQ : ∀ᶠ n in l, ∀ z, MvPolynomial.eval z (Q n) =
      t.grid (m n) (restrict (m n) (probe x V z)))
    (L : MvPolynomial σ ℝ →ₗ[ℝ] W) :
    Tendsto (fun n => L (P n) - L (Q n)) l (𝓝 0) := by
  obtain ⟨_,p,_,hp⟩ := s.probe_polys x V
  have hs := s.probe_limit x V hm hP hp L
  rw [h] at hp
  have ht := t.probe_limit x V hm hQ hp L
  simpa only [sub_self] using hs.sub ht

end Tree

#print axioms Expr.value_erase
#print axioms Tree.fork_congr
#print axioms Tree.continuum_erase
#print axioms Tree.continuum_of_rays
#print axioms Tree.grid_gap
#print axioms Tree.coord_gap
#print axioms Tree.extraction_gap

end ADM.SplitLimit
