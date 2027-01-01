import GowdyCrossPicard

/-! # Nonlinear local existence and unrestricted linearized evolution on a positive strip -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real
variable {u v w : Bundle} {l r s B D K : ℝ}

theorem linearExists : LinearExistence := by
  intro u l r s hu hl hs f hf
  obtain ⟨M,_,hm⟩ := hu.bounded
  let P : Bundle → Prop := fun v => OnStrip v l r
  have hh (v : Bundle) (hv : P v) := hu.variation hv hl
  have hi : Invariant l r P (update l r s f (variation u)) := by
    refine ⟨fun _ h => h, fun v hv => solveLine_strip hf (hh v hv) (hs.1.trans hs.2),
      fun _ _ hp hc => hc.strip hp⟩
  have hk : OnValues l r (rate l M) P (variation u) := by
    intro v w _ _ i t x A ht hn
    change |(variation u v - variation u w) i (t,x)| ≤ _
    rw [← variation_sub]
    exact variation_bound (v := v-w) hl ht.1 (fun j => hm j t x ht) hn i
  exact picard hs (show P (fun i p => f i p.2) from OnStrip.const f hf) hi hh hk

/-- The lifespan depends only on a positive lower bound on time and the sup norm.
It is independent of derivatives, spatial frequency and the location of the data slice. -/
theorem localExists : LocalExistence := by
  intro a B ha hb
  have hm : 0 < rate a (B+1) * (B+1) :=
    mul_pos (rate_pos ha (by positivity)) (by positivity)
  refine ⟨1/(rate a (B+1)*(B+1)),by positivity,?_⟩
  intro l r s hl hs hδ f hf h0
  let P := fun y : Bundle => OnStrip y l r ∧ BoundedBy y l r (B+1)
  have hh (v : Bundle) (hv : P v) := hv.1.source (ha.trans_le hl)
  have hi : Invariant l r P (update l r s f source) := by
    refine ⟨fun _ h => h.1, ?_, fun _ _ hp hc =>
      ⟨hc.strip (fun n => (hp n).1),hc.bound (fun n => (hp n).2)⟩⟩
    intro v hv
    refine ⟨solveLine_strip hf (hh v hv) (hs.1.trans hs.2),
      line_bound hs h0 ?_ hm.le ?_⟩
    · exact fun i t x ht => source_bound ha (hl.trans ht.1) (fun j => hv.2 j t x ht) i
    · rw [mul_comm]
      exact (le_div_iff₀ hm).mp hδ
  have hk : OnValues l r (rate a (B+1)) P source :=
    fun _ _ hv hw i t x _ ht hn => source_lipschitz ha (hl.trans ht.1)
      (fun j => hv.2 j t x ht) (fun j => hw.2 j t x ht) hn i
  have hp : P (fun i p => f i p.2) :=
    ⟨OnStrip.const f hf,fun i _ x _ => (h0 i x).trans (by linarith)⟩
  obtain ⟨y,hy,he,hf'⟩ := picard hs hp hi hh hk
  exact ⟨y,⟨hy.1.cont,hy.1.periodic,he⟩,hf'⟩

#print axioms linearExists
#print axioms localExists

end ADM.Gowdy.Cross.Char
