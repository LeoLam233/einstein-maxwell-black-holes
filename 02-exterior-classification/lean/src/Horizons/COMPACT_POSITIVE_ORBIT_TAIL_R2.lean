import CAUSAL
import Mathlib.Topology.Compactness.Compact

open Set Function
namespace EMClassification
variable {M : Type*} [TopologicalSpace M]

/-- Tail limits of the same parametrized orbit in the compact physical
direction bundle. The threshold is real, so arbitrary time translation
stays in the same intersection. -/
def horizonPositiveOrbitTail (φ : StationaryFlow M) (x : M) : Set M :=
  ⋂ a : ℝ, closure ((fun t => φ.eval t x) '' Ici a)

theorem horizon_positive_orbit_tail_closed (φ : StationaryFlow M) (x : M) :
    IsClosed (horizonPositiveOrbitTail φ x) :=
  isClosed_iInter (fun _ => isClosed_closure)

theorem horizon_positive_orbit_tail_nonempty_compact [T2Space M]
    (φ : StationaryFlow M) (x : M) (K : Set M) (hK : IsCompact K)
    (hOrbit : ∀ t ≥ (0:ℝ), φ.eval t x ∈ K) :
    (horizonPositiveOrbitTail φ x).Nonempty ∧
      IsCompact (horizonPositiveOrbitTail φ x) ∧ horizonPositiveOrbitTail φ x ⊆ K := by
  let Q := fun a : ℝ => closure ((fun t => φ.eval t x) '' Ici a)
  have hSub (a : ℝ) (ha : 0 ≤ a) : Q a ⊆ K :=
    closure_minimal (by rintro _ ⟨t,ht,rfl⟩; exact hOrbit t (ha.trans ht)) hK.isClosed
  have hMono : Antitone Q := fun _ _ hab => closure_mono (image_mono (Ici_subset_Ici.mpr hab))
  have hTail : horizonPositiveOrbitTail φ x = ⋂ a : Set.Ici (0:ℝ), Q a := by
    ext y
    constructor
    · intro hy
      exact mem_iInter.mpr (fun a => mem_iInter.mp hy a)
    · intro hy
      apply mem_iInter.mpr
      intro a
      exact hMono (le_max_left a 0) (mem_iInter.mp hy ⟨max a 0,le_max_right a 0⟩)
  have hDir : Directed (· ⊇ ·) (fun a : Set.Ici (0:ℝ) => Q a) := by
    intro a b
    refine ⟨⟨max (a:ℝ) b,mem_Ici.mpr ((mem_Ici.mp a.2).trans (le_max_left _ _))⟩,hMono (le_max_left _ _),hMono (le_max_right _ _)⟩
  have hNE (a : Set.Ici (0:ℝ)) : (Q a).Nonempty :=
    ⟨φ.eval a x,subset_closure ⟨a,mem_Ici.mpr le_rfl,rfl⟩⟩
  have hClosed (a : Set.Ici (0:ℝ)) : IsClosed (Q a) := isClosed_closure
  have hComp (a : Set.Ici (0:ℝ)) : IsCompact (Q a) :=
    hK.of_isClosed_subset (hClosed a) (hSub a a.2)
  have hSub' : horizonPositiveOrbitTail φ x ⊆ K := fun _ hy =>
    hSub 0 le_rfl (mem_iInter.mp hy 0)
  refine ⟨?_,hK.of_isClosed_subset (horizon_positive_orbit_tail_closed φ x) hSub',hSub'⟩
  rw [hTail]
  let _ : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0,mem_Ici.mpr le_rfl⟩⟩
  exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hDir hNE hComp hClosed

theorem horizon_positive_orbit_tail_invariant (φ : StationaryFlow M) (x : M)
    (hCont : ∀ s, Continuous (φ.eval s)) (s : ℝ) :
    MapsTo (φ.eval s) (horizonPositiveOrbitTail φ x) (horizonPositiveOrbitTail φ x) := by
  intro y hy
  apply mem_iInter.mpr
  intro a
  have hy' := mem_iInter.mp hy (a-s)
  apply closure_minimal ?_ (isClosed_closure.preimage (hCont s)) hy'
  rintro _ ⟨t,ht,rfl⟩
  rw [mem_preimage,← φ.add]
  exact subset_closure ⟨s+t,mem_Ici.mpr (by simpa only [add_comm] using (sub_le_iff_le_add.mp (mem_Ici.mp ht))),rfl⟩

end EMClassification
#print axioms EMClassification.horizon_positive_orbit_tail_closed
#print axioms EMClassification.horizon_positive_orbit_tail_nonempty_compact
#print axioms EMClassification.horizon_positive_orbit_tail_invariant