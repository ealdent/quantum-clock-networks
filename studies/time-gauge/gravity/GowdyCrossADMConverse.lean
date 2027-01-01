import GowdyCrossADMTime

/-! # Canonical area evolution is equivalent to vacuum curvature

The reconstruction condition is entirely spatial. In canonical variables
it differentiates γ+Q²/(4R) along the circle. The scale Hamilton equation
recovers the missing time constraint without prescribing it separately.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real
open ArealReduction (piAt)
set_option maxHeartbeats 1250000
set_option maxRecDepth 3200

def Reconstructs (ε L R : ℝ) (γ : Field) (d j : Data) : Prop :=
  ∀ x, flux (d.p x) (deriv d.g x) (j.p x) (deriv j.g x) =
    ε * L * deriv (fun y => γ (R/L,y) + d.g y ^ 2 / (4*R)) x

def AreaEvolution (ε L : ℝ) (φ ψ γ : Field) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ d j, Slice ε L R φ ψ d j ∧
    (∀ x, EvolvesAt ε L R φ ψ d j x) ∧ Reconstructs ε L R γ d j ∧
    HasDerivAt (piAt ε L φ γ) (-deriv (energyAt ε R d j) (log L)) R

variable {L R ε : ℝ} {φ ψ γ : Field} {d j : Data}

theorem Slice.reconstruction_iff (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Regular φ) (hγ : Regular γ) :
    Reconstructs ε L R γ d j ↔ ∀ x, dx γ (R/L,x) = Cross.current φ ψ (R/L,x) := by
  have hn : ε ≠ 0 := fun e => by simp [e] at hε
  have hs (x : ℝ) :
      deriv (fun y => γ (R/L,y) + d.g y ^ 2 / (4*R)) x =
        dx γ (R/L,x) + φ (R/L,x) * dx φ (R/L,x)/2 := by
    have hd := (hγ.x (R/L,x) (div_pos hR hL)).add
      (((d.g2.differentiable (by norm_num) x).hasDerivAt.pow 2).div_const (4*R))
    refine hd.deriv.trans ?_
    rw [h.qx hL hR hφ,h.q]
    simp only [ArealCanonical.Q,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring_nf
    rw [sq_sqrt hR.le]
  unfold Reconstructs
  refine forall_congr' fun x => ?_
  rw [h.current hL hR hφ,hs,mul_right_inj' (mul_ne_zero hn hL.ne'),add_left_inj,eq_comm]

theorem AreaEvolution.waves (h : AreaEvolution ε L φ ψ γ) (hε : ε^2 = 1)
    (hL : 0 < L) (hφ : Regular φ) (hψ : Regular ψ) : Waves φ ψ := by
  rintro ⟨t,x⟩ ht
  obtain ⟨d,j,s,hw,_,_⟩ := h _ (mul_pos hL ht)
  simpa only [mul_div_cancel_left₀ _ hL.ne'] using
    (s.hamilton_iff hε hL (mul_pos hL ht) hφ hψ x).mp (hw x)

theorem AreaEvolution.spatial (h : AreaEvolution ε L φ ψ γ) (hε : ε^2 = 1)
    (hL : 0 < L) (hφ : Regular φ) (hγ : Regular γ) : Spatial φ ψ γ := by
  rintro ⟨t,x⟩ ht
  obtain ⟨d,j,s,_,hs,_⟩ := h _ (mul_pos hL ht)
  simpa only [mul_div_cancel_left₀ _ hL.ne'] using
    (s.reconstruction_iff hε hL (mul_pos hL ht) hφ hγ).mp hs x

theorem AreaEvolution.equations (h : AreaEvolution ε L φ ψ γ) (hε : ε^2 = 1)
    (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Regular ψ) (hγ : Smooth2 γ)
    (hf : Periodic φ) : Equations φ ψ γ := by
  have hw := h.waves hε hL hφ.regular hψ
  have hs := h.spatial hε hL hφ.regular hγ.regular
  rintro ⟨t,x⟩ ht
  obtain ⟨d,j,s,_,_,hr⟩ := h _ (mul_pos hL ht)
  refine ⟨(hw _ ht).1,(hw _ ht).2,?_,hs _ ht⟩
  simpa only [mul_div_cancel_left₀ _ hL.ne'] using
    (s.time_iff hε hL (mul_pos hL ht) hφ hψ hγ hw hs hf).mp hr x

theorem area_iff (hε : ε^2 = 1) (hL : 0 < L)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hγ : Smooth2 γ) (hf : Periodic φ) :
    AreaEvolution ε L φ ψ γ ↔ Equations φ ψ γ := by
  refine ⟨fun h => h.equations hε hL hφ hψ.regular hγ hf,?_⟩
  intro he R hR
  have s := slice_data ε hL hR hφ hψ
  exact ⟨_,_,s,s.evolves hε hL hR hφ.regular hψ.regular he,
    (s.reconstruction_iff hε hL hR hφ.regular hγ.regular).mpr
      (fun x => (he (R/L,x) (div_pos hR hL)).2.2.2),
    s.backreaction hε hL hR hφ hγ he hf⟩

theorem vacuum_iff_area (hε : ε^2 = 1) (hL : 0 < L)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hγ : Smooth2 γ) (hf : Periodic φ) :
    (∀ z : ℝ × ℝ, 0 < z.1 → ∀ i j,
      ricci (levi (Scale.metric L φ ψ γ) (Scale.inverse L φ ψ γ)) i j z = 0) ↔
    AreaEvolution ε L φ ψ γ := by
  rw [Scale.vacuum_iff hL hφ.regular hψ.regular hγ.regular,area_iff hε hL hφ hψ hγ hf]

#print axioms Reconstructs
#print axioms AreaEvolution
#print axioms Slice.reconstruction_iff
#print axioms AreaEvolution.waves
#print axioms AreaEvolution.spatial
#print axioms AreaEvolution.equations
#print axioms area_iff
#print axioms vacuum_iff_area
end ADM.Gowdy.Cross.Canonical
