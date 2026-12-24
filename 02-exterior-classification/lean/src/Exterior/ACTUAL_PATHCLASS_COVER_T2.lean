import DOC_ACTUAL_PATHCLASS_COVER_SHEET_HOMEOMORPH_R2
import CAUSAL_ACTUAL_COVER_HAUSDORFF

open Set
namespace EMClassification

theorem actualPathCover_t2 {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace SpaceTimeModel X] (x0 : X) :
    @T2Space (actualPathClassCover x0) (actualPathCoverTopology x0) := by
  classical
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  have hc (x : X) : ∃ U : ActualPathCoverChart X, x ∈ U.site := by
    obtain ⟨U,hU,_⟩ := actualPathCoverChart_contains_small_center x univ isOpen_univ
      (mem_univ _)
    exact ⟨U,hU ▸ U.center.property⟩
  choose U hu using hc
  let I (x : X) := Path.Homotopic.Quotient x0 (U x).center.val
  let W (x : X) (i : I x) :=
    actualPathClassSheet x0 (U x).center.val (U x).site (U x).classLeg i
  refine actualCover_t2_of_sheetFamilies (actualPathClassProjection x0)
    (actualPathCoverProjection_continuous x0) (fun x => (U x).site) hu I W ?_ ?_ ?_ ?_
  · intro x i
    exact (actualPathCoverSheets_basis x0).isOpen ⟨U x,i,rfl⟩
  · intro x i j hij
    exact actualPathClassSheet_disjoint x0 (U x).center.val (U x).site (U x).classLeg hij
  · intro x i a ha b hb h
    let e := actualPathCoverSheet_homeomorph x0 (U x) i
    have h' : e (⟨a,ha⟩ : W x i) = e (⟨b,hb⟩ : W x i) := Subtype.ext h
    exact congrArg Subtype.val (e.injective h')
  · intro x
    exact (actualPathClassSheet_cover x0 (U x).center.val (U x).site (U x).classLeg).le

end EMClassification
#print axioms EMClassification.actualPathCover_t2
