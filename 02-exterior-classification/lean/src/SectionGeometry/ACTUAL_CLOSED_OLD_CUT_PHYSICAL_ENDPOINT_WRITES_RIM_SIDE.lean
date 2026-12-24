import TOD4_S1_ACTUAL_OLD_CUT_GLOBAL_SIDES_KEEP_PHYSICAL_CLOCK_R2
import DOC_ACTUAL_CUT_NO_CHRONOLOGY
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- At a future edge of the actual cut a past visible point is
on the globally distinguished original past side. The cut
closure in M is used literally, so the edge point need not lie
inside the DOC. The time-reversed version gives the past rim. -/
theorem ClassificationInput.actualS1_original_timelike_rim_reads_closed_cut_side
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (P F : Set H.outside) (PZ : Disjoint P (H.cutComponent a))
    (FZ : Disjoint F (H.cutComponent a)) (all : P∪F∪H.cutComponent a=univ)
    (future : ∀ x y : H.outside,Chronological H.g H.timeDirection x.val y.val→x∈F→y∈F)
    (past : ∀ x y : H.outside,Chronological H.g H.timeDirection x.val y.val→y∈P→x∈P)
    (z : M) (Z : z∈closure ((Subtype.val : H.outside→M) '' H.cutComponent a))
    (x : H.outside) :
    (Chronological H.g H.timeDirection x.val z→x∈P)∧
    (Chronological H.g H.timeDirection z x.val→x∈F) := by
  let K := (Subtype.val : H.outside→M) '' H.cutComponent a
  let _ : (𝓝[K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp Z
  have A : ∀ᶠ y in 𝓝[K] z,y∈K := self_mem_nhdsWithin
  have X : x∈P∨x∈F∨x∈H.cutComponent a := by
    have q : x∈P∪F∪H.cutComponent a := by rw [all]; exact mem_univ _
    rcases q with (q|q)|q
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr q)
  refine ⟨?_,?_⟩
  · intro R
    have op : IsOpen {y | Chronological H.g H.timeDirection x.val y} :=
      chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
        H.direction_continuous H.timelike_direction x.val
    have B : ∀ᶠ y in 𝓝 z,Chronological H.g H.timeDirection x.val y := op.eventually_mem R
    obtain ⟨y,⟨w,W,rfl⟩,C⟩ := (A.and (B.filter_mono nhdsWithin_le_nhds)).exists
    rcases X with L|R|T
    · exact L
    · exact (Set.disjoint_left.mp FZ (future x w C R) W).elim
    · exact (H.actualCut_noChronology (connectedComponentIn_subset H.cutInExterior a T)
        (connectedComponentIn_subset H.cutInExterior a W) C).elim
  · intro R
    have op : IsOpen {y | Chronological H.g H.timeDirection y x.val} :=
      chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
        H.direction_continuous H.timelike_direction x.val
    have B : ∀ᶠ y in 𝓝 z,Chronological H.g H.timeDirection y x.val := op.eventually_mem R
    obtain ⟨y,⟨w,W,rfl⟩,C⟩ := (A.and (B.filter_mono nhdsWithin_le_nhds)).exists
    rcases X with L|R|T
    · exact (Set.disjoint_left.mp PZ (past w x C L) W).elim
    · exact R
    · exact (H.actualCut_noChronology (connectedComponentIn_subset H.cutInExterior a W)
        (connectedComponentIn_subset H.cutInExterior a T) C).elim

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_timelike_rim_reads_closed_cut_side