import GowdyCrossRecoverBase

/-! # From closed strips to the pointwise transport system and back

A positive-time point belongs to the interior of a positive strip.
Differentiating the characteristic path there determines the transport
equation. In reverse, the unrestricted derivative gives the endpoint
derivative within every strip, including a degenerate strip. -/

noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter MeasureTheory Real Set
open scoped Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {s t : ℝ} {d e : Cauchy.Data} {u : Bundle} {φ ψ : Field}

def Transport (u : Bundle) : Prop :=
  ∀ (i : Face) (p : ℝ × ℝ), 0 < p.1 →
    dt (u i) p + speed i.1 * dx (u i) p = force p.1 (value u p.1 p.2) i

theorem along {f : Field} (hf : Smooth1 f) (v : ℝ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun b => f (b,p.2 + v*(b-p.1))) (dt f p + v * dx f p) p.1 := by
  have h := ((hf p hp).differentiableAt le_rfl).hasFDerivAt
  have ht : dt f p = fderiv ℝ f p (1,0) :=
    (h.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hx : dx f p = fderiv ℝ f p (0,1) :=
    (h.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv
  let line := fun b : ℝ => (b,p.2 + v*(b-p.1))
  have he : line p.1 = p := by simp [line]
  have hd : HasDerivAt line (1,v) p.1 := by
    simpa only [mul_one] using (hasDerivAt_id' p.1).prodMk
      ((((hasDerivAt_id' p.1).sub_const p.1).const_mul v).const_add p.2)
  have hh : HasFDerivAt f (fderiv ℝ f p) (line p.1) := by rw [he]; exact h
  have hk : (1,v) = ((1,0) : ℝ × ℝ) + v • ((0,1) : ℝ × ℝ) := by ext <;> simp
  have hu := hh.comp_hasDerivAt p.1 hd
  rw [hk,map_add,map_smul,smul_eq_mul,← ht,← hx] at hu
  exact hu

theorem Global.transport (h : Global u) (hu : ∀ i, Smooth1 (u i)) : Transport u := by
  intro i p hp
  have hl : p.1/2 < p.1 := half_lt_self hp
  have hr : p.1 < p.1+1 := lt_add_one _
  have hv := (h (p.1/2) (p.1+1) (half_pos hp) (hl.trans hr).le).advect i p.1 p.2 ⟨hl.le,hr.le⟩
  exact (along (hu i) (speed i.1) p hp).unique (hv.hasDerivAt (Icc_mem_nhds hl hr))

theorem Global.circle (h : Global u) (i : Face) : Periodic (u i) :=
  fun t ht => (h t t ht le_rfl).periodic i t ⟨le_rfl,le_rfl⟩

theorem Transport.global_of_periodic (h : Transport u) (hu : ∀ i, Smooth1 (u i))
    (hc : ∀ i, Periodic (u i)) : Global u := by
  intro l r hl _
  refine ⟨fun i => (hu i).cont.mono (fun _ hq => hl.trans_le hq.1.1),
    fun i t ht => hc i t (hl.trans_le ht.1),?_⟩
  intro i t x ht
  have hp := hl.trans_le ht.1
  rw [← (h i (t,x) hp)]
  exact (along (hu i) (speed i.1) (t,x) hp).hasDerivWithinAt

theorem Transport.replace {v : Bundle} (h : Transport u)
    (he : ∀ i (p : ℝ × ℝ), 0 < p.1 → v i p = u i p) : Transport v := by
  intro i p hp
  have hv : value v p.1 p.2 = value u p.1 p.2 := funext fun j => he j p hp
  rw [dt_congr (he i) p hp,dx_congr (he i) p hp,hv,h i p hp]

#print axioms Transport
#print axioms along
#print axioms Global.transport
#print axioms Global.circle
#print axioms Transport.global_of_periodic
#print axioms Transport.replace

end ADM.Gowdy.Cross.Char
