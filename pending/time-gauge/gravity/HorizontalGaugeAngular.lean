import HorizontalGaugeProbe

/-! # The directional statistic determines the full flat metric

Cubic symmetry suffices. A finite average of twelve signed permutations
at a point of largest Euclidean length replaces integration over a
possibly nonsmooth level set. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
namespace Angular
open Matrix
abbrev Axis := Fin 3
abbrev V := Axis → ℝ
abbrev Table := Matrix Axis Axis ℝ

def sq (x : V) : ℝ := ∑ i, (x i)^2

def turn (x : V) : V := ![x 1,x 2,x 0]

def flip (i : Axis) (x : V) : V := fun j => if i = j then -x j else x j

structure Cubic (C : V → ℝ) : Prop where
  cont : Continuous C
  vanishes : C 0 = 0
  positive : ∀ y, y ≠ 0 → 0 < C y
  dilation : ∀ y, ∀ t : ℝ, 0 < t → t < 1 → y ≠ 0 → C (t • y) < C y
  turn_eq : ∀ y, C (turn y) = C y
  flip_eq : ∀ i y, C (flip i y) = C y

variable {C : V → ℝ}

theorem homogeneous {m : ℕ} (hm : 0 < m) (hc : Continuous C)
    (hz : C 0 = 0) (hp : ∀ y, y ≠ 0 → 0 < C y)
    (he : ∀ t : ℝ, 0 < t → ∀ y, C (t • y) = t^m * C y)
    (ht : ∀ y, C (turn y) = C y) (hf : ∀ i y, C (flip i y) = C y) : Cubic C := by
  refine ⟨hc,hz,hp,?_,ht,hf⟩
  intro y t h₁ h₂ hy
  rw [he t h₁]
  exact mul_lt_of_lt_one_left (hp _ hy) (pow_lt_one₀ h₁.le h₂ hm.ne')

theorem largest (h : Cubic C) :
    ∃ x, 0 < sq x ∧ ∀ y, C y = C x → sq y ≤ sq x := by
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) h.cont.continuousOn
  have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  have hcz : 0 < C z := h.positive z (by intro he; simp [he] at hz')
  let D : Set V := {y | C y = C z}
  have hs : D ⊆ Metric.closedBall (0:V) 1 := by
    intro y hy
    change C y = C z at hy
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hgt
    have hpos : 0 < ‖y‖ := zero_lt_one.trans hgt
    have h₁ := h.dilation y (‖y‖⁻¹) (inv_pos.mpr hpos) (inv_lt_one_of_one_lt₀ hgt)
      (norm_pos_iff.mp hpos)
    have h₂ : ‖y‖⁻¹ • y ∈ Metric.sphere (0:V) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    exact h₁.not_ge (hy.trans_le (hm h₂))
  have hi : IsCompact D := (isCompact_closedBall (0:V) 1).of_isClosed_subset
    (isClosed_eq h.cont continuous_const) hs
  have hc : Continuous sq := continuous_finset_sum _ fun i _ => (continuous_apply i).pow _
  obtain ⟨x,hx,hmax⟩ := hi.exists_isMaxOn ⟨z,rfl⟩ hc.continuousOn
  change C x = C z at hx
  have hn : x ≠ 0 := by
    intro hx'
    rw [hx',h.vanishes] at hx
    exact hcz.ne hx
  obtain ⟨i,hne⟩ := Function.ne_iff.mp hn
  have hsx : 0 < sq x := Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hne⟩
  exact ⟨x,hsx,fun y hy => hmax (show y ∈ D from hy.trans hx)⟩

/-- Sum over the identity and the three single reflections. -/
def sample (T : Table) (x : V) : ℝ :=
  sq (T *ᵥ x) + ∑ i, sq (T *ᵥ flip i x)

private theorem sample_eq (T : Table) (x : V) :
    sample T x = 4 * ∑ i, ∑ j, (T i j)^2 * (x j)^2 := by
  simp [sample,sq,Fin.sum_univ_three,mulVec,dotProduct,flip]
  ring

def mass (T : Table) : ℝ := ∑ i, ∑ j, (T i j)^2

theorem orbit_sum (T : Table) (x : V) :
    sample T x + sample T (turn x) + sample T (turn (turn x)) =
      4 * mass T * sq x := by
  simp [sample_eq,mass,sq,turn,Fin.sum_univ_three]
  ring

theorem mass_le (h : Cubic C) (T : Table) (ht : ∀ x, C (T *ᵥ x) = C x) :
    mass T ≤ 3 := by
  obtain ⟨x,hx,hm⟩ := largest h
  have h₁ (y : V) (hy : C y = C x) : sample T y ≤ 4 * sq x := by
    have hh (i : Axis) := hm _ ((ht (flip i y)).trans ((h.flip_eq i y).trans hy))
    rw [sample,Fin.sum_univ_three]
    linarith only [hh 0,hh 1,hh 2,hm _ ((ht y).trans hy)]
  have h₂ := h₁ _ (h.turn_eq x)
  have h₃ := h₁ _ ((h.turn_eq (turn x)).trans (h.turn_eq x))
  apply le_of_mul_le_mul_right _ hx
  linarith only [h₁ x rfl,h₂,h₃,orbit_sum T x]

private theorem mass_diff (T S : Table) :
    mass (Tᵀ - S) = mass T + mass S - 2 * trace (T * S) := by
  simp [mass,trace,Fin.sum_univ_three,mul_apply]
  ring

private theorem zero_of_mass {T : Table} (ht : mass T ≤ 0) : T = 0 := by
  have hp (i : Axis) : 0 ≤ ∑ j, (T i j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  ext i j
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  exact (Finset.single_le_sum (f:=fun j => (T i j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans ((Finset.single_le_sum (f:=fun i => ∑ j, (T i j)^2)
    (fun i _ => hp i) (Finset.mem_univ i)).trans ht)

theorem orthogonal (h : Cubic C) (T S : Table) (hi : T * S = 1)
    (ht : ∀ x, C (T *ᵥ x) = C x) : Tᵀ = S := by
  have hs (x : V) : C (S *ᵥ x) = C x := by
    simpa only [mulVec_mulVec,hi,one_mulVec] using (ht (S *ᵥ x)).symm
  apply sub_eq_zero.mp
  apply zero_of_mass
  rw [mass_diff,hi,trace_one]
  norm_num [Axis]
  linarith only [mass_le h T ht,mass_le h S hs]

/-- The complete three by three pullback metric is determined even
when the initial angular spectrum is anisotropic. -/
theorem gram (h : Cubic C) (A B A' B' : Table)
    (ha : A * A' = 1) (ha' : A' * A = 1) (hb : B * B' = 1) (hb' : B' * B = 1)
    (hr : ∀ x, C (A *ᵥ x) = C (B *ᵥ x)) : Aᵀ * A = Bᵀ * B := by
  let T := B * A'
  have hi : T * (A * B') = 1 := by
    unfold T
    rw [← mul_assoc,mul_assoc B,ha',mul_one,hb]
  have ht (x : V) : C (T *ᵥ x) = C x := by
    unfold T
    rw [← mulVec_mulVec,← hr, mulVec_mulVec,ha,one_mulVec]
  have hs : Tᵀ * T = 1 := by
    rw [orthogonal h T (A * B') hi ht]
    unfold T
    rw [← mul_assoc,mul_assoc A,hb',mul_one,ha]
  have hta : T * A = B := by unfold T; rw [mul_assoc,ha',mul_one]
  rw [← hta,transpose_mul,mul_assoc Aᵀ,← mul_assoc Tᵀ,hs,one_mul]

#print axioms orthogonal
#print axioms gram
#print axioms largest
#print axioms orbit_sum
#print axioms mass_le
end Angular
end ADM.MovingGauge.Horizontal
