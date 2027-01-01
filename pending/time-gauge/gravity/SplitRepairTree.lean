import SplitRepairExact

/-! # Arbitrary pure spatial Lie words and iterated translations -/
noncomputable section
namespace ADM.Split.W
open SplitLimit SplitWick TorusSpace Finset
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Filter
open Wave.Cube (Frequency)
open scoped Topology

/-- Any bracketing of spatial leaves, with either stencil at each leaf.
The second index records the iterated continuum Lie bracket. -/
inductive SpatialWord : SplitLimit.Tree Slot → Vec R → Prop where
  | original (X : Vec R) : SpatialWord (D X) X
  | corrected (X : Vec R) : SpatialWord (DFix X) X
  | fork {s t X Y} (hs : SpatialWord s X) (ht : SpatialWord t Y) :
    SpatialWord (.fork s t) (chart.br X Y)

variable {s t : SplitLimit.Tree Slot} {X : Vec R}

theorem SpatialWord.mixed (hs : SpatialWord s X) (n : ℕ) : (model n s).On MixedPair := by
  induction hs with
  | original X => exact mixed_shift n X
  | corrected X => exact mixed_shiftFix n X
  | fork _ _ h k => exact mixed_bracket h k

theorem SpatialWord.safe (hs : SpatialWord s X) : Safe s := by
  induction hs with
  | original _ | corrected _ => trivial
  | fork h k a b => exact ⟨a,b,fun j => mixed_exact (h.mixed (index j)) (k.mixed (index j))⟩

theorem SpatialWord.continuum (hs : SpatialWord s X) : s.continuum = (D X).continuum := by
  induction hs with
  | original _ => rfl
  | corrected X => exact shiftFix_continuum X
  | fork _ _ h k => exact (Tree.fork_congr h k).trans (DD _ _)

theorem SpatialWord.limit (hs : SpatialWord s X) :
    Wave.Converges (fun j => quantum j s) (form (shiftFix X)) :=
  hs.safe.limit (hs.continuum.trans (shiftFix_continuum X).symm)

theorem SpatialWord.compare (hs : SpatialWord s X) (ht : SpatialWord t X)
    (u v : Grid.Poly Frequency Slot) :
    Tendsto (fun j => Grid.gram u (quantum j s v) - Grid.gram u (quantum j t v))
      atTop (𝓝 0) :=
  hs.safe.compare ht.safe (hs.continuum.trans ht.continuum.symm) u v

/-- Apply the first vector field on the outside of the bracket. -/
def wrap (d : Vec R → SplitLimit.Tree Slot) (xs : List (Vec R)) (s : SplitLimit.Tree Slot) :=
  xs.foldr (fun Y t => Tree.fork (d Y) t) s

theorem Safe.wrap_fix (hs : Safe s) (xs : List (Vec R)) (hx : ∀ Y ∈ xs, Translation Y) :
    Safe (wrap DFix xs s) := by
  induction xs with
  | nil => exact hs
  | cons Y xs ih =>
    exact (ih (fun Z h => hx Z (List.mem_cons_of_mem _ h))).with_shiftFix
      (hx Y List.mem_cons_self)

theorem wrap_continuum (he : s.continuum = t.continuum) (xs : List (Vec R)) :
    (wrap DFix xs s).continuum = (wrap D xs t).continuum := by
  induction xs with
  | nil => exact he
  | cons Y _ ih => exact Tree.fork_congr (shiftFix_continuum Y) ih

/-- The target can be read using the original shift at every outer leaf. -/
theorem Safe.wrap_limit (hs : Safe s) (xs : List (Vec R)) (hx : ∀ Y ∈ xs, Translation Y) :
    Wave.Converges (fun j => quantum j (wrap DFix xs s)) (form (wrap D xs s).expansion) :=
  (hs.wrap_fix xs hx).limit
    ((wrap_continuum (s:=s) rfl xs).trans (Tree.continuum_expansion _))

theorem Safe.wrap_compare (hs : Safe s) (ht : Safe t) (he : s.continuum = t.continuum)
    (xs : List (Vec R)) (hx : ∀ Y ∈ xs, Translation Y) (u v : Grid.Poly Frequency Slot) :
    Tendsto (fun j => Grid.gram u (quantum j (wrap DFix xs s) v) -
      Grid.gram u (quantum j (wrap DFix xs t) v)) atTop (𝓝 0) :=
  (hs.wrap_fix xs hx).compare (ht.wrap_fix xs hx)
    ((wrap_continuum he xs).trans (wrap_continuum (s:=t) rfl xs).symm) u v

theorem wrap_normal (xs : List (Vec R)) (f : R) :
    (wrap DFix xs (C f)).continuum = (C (xs.foldr lapseRate f)).continuum := by
  induction xs with
  | nil => rfl
  | cons Y xs ih =>
    exact (Tree.fork_congr (s:=DFix Y) rfl ih).trans (DC_fix Y _)

theorem translations_normal (xs : List (Vec R)) (hx : ∀ Y ∈ xs, Translation Y) (f : R) :
    Wave.Converges (fun j => quantum j (wrap DFix xs (C f))) (form (normal (xs.foldr lapseRate f))) :=
  ((show Safe (C f) from trivial).wrap_fix xs hx).limit (wrap_normal xs f)

#print axioms SpatialWord
#print axioms SpatialWord.mixed
#print axioms SpatialWord.safe
#print axioms SpatialWord.continuum
#print axioms SpatialWord.limit
#print axioms SpatialWord.compare
#print axioms wrap
#print axioms Safe.wrap_fix
#print axioms wrap_continuum
#print axioms Safe.wrap_limit
#print axioms Safe.wrap_compare
#print axioms wrap_normal
#print axioms translations_normal
end ADM.Split.W
