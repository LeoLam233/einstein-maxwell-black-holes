import CAUSAL
import Mathlib.Topology.Compactness.Compact

open Set Function
namespace EMClassification
variable {M : Type*} [TopologicalSpace M]

/-- Tail limits of the same parametrized orbit in the compact physical
direction bundle. The threshold is real, so arbitrary time translation
stays in the same intersection. -/
def horizonActualOneSidedPhaseTail (c : ℝ → M) : Set M :=
  ⋂ a : ℝ, closure (c '' Ici a)

theorem horizon_actual_one_sided_phase_tail_closed (c : ℝ → M) :
    IsClosed (horizonActualOneSidedPhaseTail c) :=
  isClosed_iInter (fun _ => isClosed_closure)

theorem horizon_actual_one_sided_phase_tail_nonempty_compact [T2Space M]
    (c : ℝ → M) (K : Set M) (hK : IsCompact K)
    (hOrbit : ∀ t ≥ (0:ℝ), c t ∈ K) :
    (horizonActualOneSidedPhaseTail c).Nonempty ∧
      IsCompact (horizonActualOneSidedPhaseTail c) ∧ horizonActualOneSidedPhaseTail c ⊆ K := by
  let Q := fun a : ℝ => closure (c '' Ici a)
  have hSub (a : ℝ) (ha : 0 ≤ a) : Q a ⊆ K :=
    closure_minimal (by rintro _ ⟨t,ht,rfl⟩; exact hOrbit t (ha.trans ht)) hK.isClosed
  have hMono : Antitone Q := fun _ _ hab => closure_mono (image_mono (Ici_subset_Ici.mpr hab))
  have hTail : horizonActualOneSidedPhaseTail c = ⋂ a : Set.Ici (0:ℝ), Q a := by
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
    ⟨c a,subset_closure ⟨a,mem_Ici.mpr le_rfl,rfl⟩⟩
  have hClosed (a : Set.Ici (0:ℝ)) : IsClosed (Q a) := isClosed_closure
  have hComp (a : Set.Ici (0:ℝ)) : IsCompact (Q a) :=
    hK.of_isClosed_subset (hClosed a) (hSub a a.2)
  have hSub' : horizonActualOneSidedPhaseTail c ⊆ K := fun _ hy =>
    hSub 0 le_rfl (mem_iInter.mp hy 0)
  refine ⟨?_,hK.of_isClosed_subset (horizon_actual_one_sided_phase_tail_closed c) hSub',hSub'⟩
  rw [hTail]
  let _ : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0,mem_Ici.mpr le_rfl⟩⟩
  exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hDir hNE hComp hClosed


end EMClassification
#print axioms EMClassification.horizon_actual_one_sided_phase_tail_nonempty_compact
