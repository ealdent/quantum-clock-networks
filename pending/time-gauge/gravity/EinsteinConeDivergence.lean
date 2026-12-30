import EinsteinConeThreshold

/-! # Escape in the physical Hilbert norm

Only the moduli of the measured circular components need to converge.
Arbitrary phases and contributions orthogonal to all those tests are allowed.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open Filter Flow.DeSitter.Torus
open Real
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 850000
open EinsteinVertex.Collinear
open scoped Topology InnerProductSpace

variable (e : Catalog) (c t : ℝ) (B : Ordered e → ℂ)

/-- A divergent family of modal squares forces norm divergence for every
net realizing the limiting magnitudes. This includes nonmonotone cutoffs. -/
theorem escape (hn : ¬ Summable (fun g => ‖B g‖^2))
    {α : Type} {L : Filter α} (ψ : α → fixed e)
    (hl : ∀ g : Ordered e, Tendsto (fun a => ‖⟪g.val.excited e c t,ψ a⟫_ℂ‖) L (𝓝 ‖B g‖)) :
    Tendsto (fun a => ‖ψ a‖) L atTop := by
  apply tendsto_atTop.mpr
  intro M
  have ex : ∃ A : Finset (Ordered e), M^2 < ∑ g ∈ A, ‖B g‖^2 := by
    by_contra! h
    exact hn (summable_of_sum_le (fun _ => sq_nonneg _) h)
  obtain ⟨A,hA⟩ := ex
  have ht : Tendsto (fun a => ∑ g ∈ A, ‖⟪g.val.excited e c t,ψ a⟫_ℂ‖^2)
      L (𝓝 (∑ g ∈ A, ‖B g‖^2)) :=
    tendsto_finset_sum _ fun g _ => (hl g).pow 2
  filter_upwards [ht.eventually (lt_mem_nhds hA)] with a h
  have he := (Burst.plus e c t).sum_inner_products_le (s := A) (ψ a)
  exact le_of_sq_le_sq (h.le.trans he) (norm_nonneg _)

/-- Unbounded norm of the ordered finite sums in the physical sector. -/
theorem ordered_diverges (hn : ¬ Summable (fun g => ‖B g‖^2)) :
    Tendsto (fun s : Finset (Ordered e) => ‖∑ g ∈ s, Burst.term e c t B g‖) atTop atTop := by
  classical
  apply escape e c t B hn
  intro g
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({g} : Finset (Ordered e))] with s hs
  have h : g ∈ s := hs (Finset.mem_singleton_self g)
  rw [inner_sum,Finset.sum_eq_single_of_mem g h,Burst.inner_positive,if_pos rfl]
  intro k _ hne
  rw [Burst.inner_positive,if_neg hne.symm]

/-- In particular, any exhaustion by finite sets of sites diverges.
Compose with a cofinal net of cutoffs to obtain a particular exhaustion. -/
theorem diverges (hn : ¬ Summable (fun g => ‖B g‖^2)) :
    Tendsto (fun s : Finset Site => ‖∑ g ∈ cutoff e s, Burst.term e c t B g‖) atTop atTop :=
  (ordered_diverges e c t B hn).comp (cutoff_tendsto e)

#print axioms escape
#print axioms ordered_diverges
#print axioms diverges

end ADM.Quantum.HJ.TensorCubic.Shell
