import ModularTime.Branches

namespace ModularTime.Epoch
open Set
noncomputable section

open Function Equiv Filter Topology Ruler
variable {X : Type*} [MetricSpace X] {f g h : ℝ → X} {a b : ℝ}

theorem NoFork.keep (nf : NoFork X) (c : Continuous f)
    (i : InjOn f (Icc a b)) (d : Continuous g)
    (start : g 0 ∈ f '' Icc a b)
    (avoid : ∀ t ∈ Icc (0:ℝ) 1, g t ≠ f a ∧ g t ≠ f b) :
    g 1 ∈ f '' Icc a b := by
  by_contra miss
  let A := f '' Icc a b
  let S := Icc (0:ℝ) 1 ∩ g ⁻¹' A
  have k : IsCompact S := isCompact_Icc.inter_right
    ((isCompact_Icc.image c).isClosed.preimage d)
  obtain ⟨t,⟨ht,m⟩,last⟩ :=
    k.exists_isGreatest ⟨0,⟨le_rfl,zero_le_one⟩,start⟩
  have l : t < 1 := ht.2.lt_of_ne fun e => miss (e ▸ m)
  have beyond (s : ℝ) (u : 0 < s) (v : s ≤ 1) : g (stretch t 1 s) ∉ A := by
    intro h
    have j := last (show stretch t 1 s ∈ S from ⟨⟨ht.1.trans
      (stretch_between l.le ⟨u.le,v⟩).1.1,(stretch_between l.le ⟨u.le,v⟩).1.2⟩,h⟩)
    change stretch t 1 s ≤ t at j
    unfold stretch at j
    nlinarith
  obtain ⟨x,hx,e⟩ := (show g t ∈ A from m)
  have r : x ∈ Ioo a b :=
    ⟨hx.1.lt_of_ne fun q => (avoid t ht).1 (e.symm.trans (congrArg f q.symm)),
     hx.2.lt_of_ne fun q => (avoid t ht).2 (e.symm.trans (congrArg f q))⟩
  exact Arm.interior nf c i r (g := g ∘ stretch t 1)
    ⟨d.comp (by unfold stretch;fun_prop),by simp [stretch,e],
      fun s u v h => beyond s u v ⟨x,hx,h.symm⟩⟩ beyond

theorem NoFork.contain (nf : NoFork X) (c : Continuous f)
    (i : InjOn f (Icc a b)) (d : Continuous g)
    {S : Set ℝ} (o : S.OrdConnected) {x : ℝ} (u : x ∈ S)
    (start : g x ∈ f '' Icc a b)
    (avoid : ∀ t ∈ S, g t ≠ f a ∧ g t ≠ f b) : MapsTo g S (f '' Icc a b) := by
  intro y v
  let w := g ∘ stretch x y
  have e (t : ℝ) (k : t ∈ Icc (0:ℝ) 1) : stretch x y t ∈ S := by
    rcases le_total x y with h|h
    · exact o.out u v (stretch_between h k).1
    exact o.out v u (stretch_between h k).2
  have m := nf.keep c i (g := w) (d.comp (by unfold stretch;fun_prop))
    (by simpa [w,stretch] using start) fun t h => avoid _ (e t h)
  simpa [w,stretch] using m

/-- Recover a coordinate on a compact arc from its image. -/
theorem recover (c : Continuous f) (i : InjOn f (Icc a b)) (d : Continuous g)
    {S : Set ℝ} (m : MapsTo g S (f '' Icc a b)) :
    ∃ v : ℝ → ℝ, ContinuousOn v S ∧ ∀ t ∈ S, v t ∈ Icc a b ∧ f (v t) = g t := by
  let v := fun t => invFunOn f (Icc a b) (g t)
  have e (t) (h : t ∈ S) : v t ∈ Icc a b ∧ f (v t) = g t := invFunOn_pos (m h)
  refine ⟨v,?_,e⟩
  let w := fun t : S => (⟨v t,(e t t.property).1⟩ : Icc a b)
  have emb := (c.continuousOn.restrict (s := Icc a b)).isClosedEmbedding i.injective
  have k : Continuous w := emb.isInducing.continuous_iff.mpr
    (show Continuous ((Icc a b).restrict f ∘ w) from
      (show (Icc a b).restrict f ∘ w = S.restrict g from
        funext fun t => (e t t.property).2).symm ▸ d.continuousOn.restrict)
  exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp k)
end
end ModularTime.Epoch
