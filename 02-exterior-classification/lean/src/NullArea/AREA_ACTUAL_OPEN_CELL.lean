import NULL_AREA_ACTUAL_BEAM_BOX_BOREL_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The actual affine parameter domain cut by a genuine Borel cell
of the sphere atlas and a physical compact graph box. -/
def actualBeamBox_openCell {x₀ : H.outside}
    {R : ℝ} (hR : H.R < R) (t : ℝ) (a : ActualEndUnitSphere)
    (C : Set ActualEndUnitSphere) (W : Set M) : Set SpaceModel :=
  {c : SpaceModel |
    let b := rayParameterFrame.symm c
    let e := extChartAt LabelPlaneModel a
    b.2 ∈ e.target ∧ (b.1,e.symm b.2) ∈ H.openRayParameters x₀ hR t ∧
      H.sphereRayEndpoint R t (b.1,e.symm b.2) ∈ W ∧ e.symm b.2 ∈ C}

theorem actualBeamBox_openCell_measurable {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) {C : Set ActualEndUnitSphere} {W : Set M}
    (hC : MeasurableSet C) (hW : MeasurableSet W) :
    MeasurableSet (H.actualBeamBox_openCell (x₀:=x₀) hR t a C W) := by
  let e := extChartAt LabelPlaneModel a
  let D : Set SpaceModel := {c | (rayParameterFrame.symm c).2 ∈ e.target}
  let e' : D → ActualEndUnitSphere := fun x => e.symm (rayParameterFrame.symm x.val).2
  have hD : IsOpen D :=
    (isOpen_extChartAt_target a).preimage (continuous_snd.comp rayParameterFrame.symm.continuous)
  have hE : Continuous e' :=
    continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_extChartAt_symm a).comp
        (continuous_snd.comp rayParameterFrame.symm.continuous).continuousOn (fun _ h => h))
  have hc : MeasurableSet ((Subtype.val : D → SpaceModel) '' (e' ⁻¹' C)) :=
    (MeasurableEmbedding.subtype_coe hD.measurableSet).measurableSet_image' (hC.preimage hE.measurable)
  have hB := H.actualBeamBox_openParameters_measurable (x₀:=x₀) (hR:=hR) (t:=t) hs a hW
  convert hB.inter hc using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨hx.1,hx.2.1,hx.2.2.1⟩,⟨⟨x,hx.1⟩,hx.2.2.2,rfl⟩⟩
  · rintro ⟨h,⟨y,hY,rfl⟩⟩
    exact ⟨h.1,h.2.1,h.2.2,hY⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_openCell_measurable
