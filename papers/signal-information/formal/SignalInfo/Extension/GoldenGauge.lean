import SignalInfo.Extension.GoldenTransport

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

open SignalInfo.BlockDomination SignalLab
variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {K G : RMat (Fin n)} {R : Ensemble n E} {U : Blocks (Fin n) E}
  {q : Fin n → E → ℝ}

variable {M : RMat (Fin n)} {i j l : Fin n} {V W : CMat E}

/-- Root coordinates for the weighted supports. Multiplying by the
density on the right compares operators on exactly the live columns. -/
structure RootGauge (K : RMat (Fin n)) (U : Blocks (Fin n) E)
    (q : Fin n → E → ℝ) (r : Fin n → Fin n) (V : Fin n → CMat E) : Prop where
  out : ∀ i, V i * (V i)ᴴ * D (q i) = D (q i)
  inward : ∀ i, (V i)ᴴ * V i * D (q (r i)) = D (q (r i))
  transport : ∀ i, (V i)ᴴ * D (q i) * V i = D (q (r i))
  edge : ∀ i j, i ≠ j → 0 < K i j →
    r i = r j ∧ U i j * D (q j) = V i * (V j)ᴴ * D (q j)
  onEdge : ∀ i j, i ≠ j → 0 < K i j →
    U i j * (U i j)ᴴ * liveProj (q i) = liveProj (q i) ∧
    (U i j)ᴴ * U i j * liveProj (q j) = liveProj (q j) ∧
    (U i j)ᴴ * D (q i) * U i j = D (q j)

variable [Nonempty E]

theorem Route.agree (m : ∀ i j, 0 ≤ M i j) (k : M.IsHermitian)
    (u : EdgeData M U q) (d : Saturates M U q)
    (v : Route M U i j V) (w : Route M U i j W) :
    V * D (q j) = W * D (q j) := by
  have a := ((v.join (w.back k u)).closed m u (d i)).1
  calc
    _ = V * (Wᴴ * W * D (q j)) := by rw [(w.returns m k u d).2.1]
    _ = V * Wᴴ * D (q i) * W := by
      simp only [Matrix.mul_assoc,w.move u]
    _ = W * D (q j) := by rw [a,w.move u]

/-- A common coordinate system on each connected component, obtained
from arbitrary root paths. No spanning tree needs to be specified. -/
theorem goldenGauge (m : ∀ i j, 0 ≤ M i j) (k : M.IsHermitian)
    (u : EdgeData M U q) (d : Saturates M U q) :
    ∃ (r : Fin n → Fin n) (V : Fin n → CMat E),
      RootGauge M U q r V ∧
      (∀ i j, exp ℝ M i j ≠ 0 → r i = r j) ∧
      ∀ i j, (V i)ᴴ * (exp ℝ (coupled M U) i j * D (q j)) * V j =
        exp ℝ M i j • D (q (r j)) := by
  obtain ⟨r,V,w,s⟩ := routeRoots k u
  have same (i j : Fin n) (h : exp ℝ M i j ≠ 0) : r i = r j := by
    obtain ⟨W,t⟩ := existsRoute (U := U) m h
    exact s i j W t
  have path (i j : Fin n) (h : r i = r j) : Route M U i j (V i * (V j)ᴴ) := by
    have a : Route M U i (r j) (V i) := by rw [← h]; exact w i
    exact a.join ((w j).back k u)
  have e (i) := (w i).returns m k u d
  have b (i) := (w i).transported m k u d
  refine ⟨r,V,⟨fun i => (e i).1, fun i => (e i).2.1,b,?_,?_⟩,same,?_⟩
  · intro i j _ p
    have a : Route M U i j (U i j) := Route.single p
    have f := s i j _ a
    exact ⟨f,a.agree m k u d (path i j f)⟩
  · intro i j _ p
    have a : Route M U i j (U i j) := Route.single p
    have z := a.returns m k u d
    exact ⟨z.2.2.1,z.2.2.2,a.transported m k u d⟩
  intro i j
  by_cases h : exp ℝ M i j = 0
  · have t := domination _ _ (edgeBound m u) i j
    rw [h,norm_le_zero_iff] at t
    simp [t,h]
  have f := same i j h
  have l := (e i).2.1
  rw [f] at l
  rw [(path i j f).heat m k u d,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc] at b l ⊢
  rw [b,l]

end SignalRead.Extension
