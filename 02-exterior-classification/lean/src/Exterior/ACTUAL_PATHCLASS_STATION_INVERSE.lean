import DOC_ACTUAL_PATHCLASS_COVER_SHEET_HOMEOMORPH_R2
import CAUSAL_ACTUAL_STATION_AMBIENT_READ

open Set
namespace EMClassification

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace SpaceTimeModel X]

/-- An actual path-class sheet's inverse reads the underlying physical
point in the smaller causal station. The ambient representation of
that station does not introduce another sheet or another lift. -/
noncomputable def actualPathCoverStationInverse
    (D : Set M) [ChartedSpace SpaceTimeModel D]
    (x0 : D) (U : ActualPathCoverChart D)
    (N : Set D) (hNU : N ⊆ U.site)
    (i : Path.Homotopic.Quotient x0 U.center.val) :
    (Subtype.val '' N : Set M) → actualPathClassCover x0 :=
  fun z =>
    let a := actualStationAmbientRead D N z
    let b : U.site := ⟨a.val,hNU a.property⟩
    ⟨b.val,i.trans (U.classLeg b)⟩

theorem actualPathCoverStationInverse_projection
    (D : Set M) [ChartedSpace SpaceTimeModel D]
    (x0 : D) (U : ActualPathCoverChart D)
    (N : Set D) (hNU : N ⊆ U.site)
    (i : Path.Homotopic.Quotient x0 U.center.val) (z : (Subtype.val '' N : Set M)) :
    (actualPathClassProjection x0 (actualPathCoverStationInverse D x0 U N hNU i z)).val
      = z.val := rfl

theorem actualPathCoverStationInverse_continuous
    (D : Set M) [ChartedSpace SpaceTimeModel D]
    (x0 : D) (U : ActualPathCoverChart D)
    (N : Set D) (hNU : N ⊆ U.site)
    (i : Path.Homotopic.Quotient x0 U.center.val) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    Continuous (actualPathCoverStationInverse D x0 U N hNU i) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let A : (Subtype.val '' N : Set M) → U.site :=
    fun z => ⟨(actualStationAmbientRead D N z).val,hNU (actualStationAmbientRead D N z).property⟩
  have hA : Continuous A := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (actualStationAmbientRead_continuous D N)
  let e := actualPathCoverSheet_homeomorph x0 U i
  exact continuous_subtype_val.comp (e.symm.continuous.comp hA)

theorem actualPathCoverStationInverse_left
    (D : Set M) [ChartedSpace SpaceTimeModel D]
    (x0 : D) (U : ActualPathCoverChart D)
    (N : Set D) (hNU : N ⊆ U.site)
    (i : Path.Homotopic.Quotient x0 U.center.val)
    (y : actualPathClassCover x0)
    (hy : y ∈ actualPathClassSheet x0 U.center.val U.site U.classLeg i)
    (z : (Subtype.val '' N : Set M)) (h : z.val = (actualPathClassProjection x0 y).val) :
    actualPathCoverStationInverse D x0 U N hNU i z = y := by
  obtain ⟨b,hb⟩ := hy
  have hval := (congrArg (fun a : actualPathClassCover x0 =>
    (actualPathClassProjection x0 a).val) hb).trans h.symm
  let a := actualStationAmbientRead D N z
  have he : (⟨a.val,hNU a.property⟩ : U.site) = b :=
    Subtype.ext (Subtype.ext hval.symm)
  change (⟨a.val,i.trans (U.classLeg ⟨a.val,hNU a.property⟩)⟩ :
    actualPathClassCover x0) = y
  exact (congrArg (fun w : U.site => (⟨w.val,i.trans (U.classLeg w)⟩ :
    actualPathClassCover x0)) he).trans hb

end EMClassification

#print axioms EMClassification.actualPathCoverStationInverse_projection
#print axioms EMClassification.actualPathCoverStationInverse_continuous
#print axioms EMClassification.actualPathCoverStationInverse_left
