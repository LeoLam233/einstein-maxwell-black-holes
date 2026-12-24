import RAY_ACTUAL_OPEN_ENDPOINT_BOREL
import NULL_AREA_AFFINE_PARAMETER_FRAME_R3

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

/-- The physical admissibility and box preprocessing is Borel in the
actual affine parameter coordinates. This uses continuity on the
real open-segment subspace and restriction to a single label chart. -/
theorem actualBeamBox_openParameters_measurable {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) {W : Set M} (hW : MeasurableSet W) :
    MeasurableSet {c : SpaceModel |
      let b := rayParameterFrame.symm c
      let e := extChartAt LabelPlaneModel a
      b.2 ∈ e.target ∧ (b.1,e.symm b.2) ∈ H.openRayParameters x₀ hR t ∧
        H.sphereRayEndpoint R t (b.1,e.symm b.2) ∈ W} := by
  let e := extChartAt LabelPlaneModel a
  let J : SpaceModel → ℝ × ActualEndUnitSphere :=
    fun c => ((rayParameterFrame.symm c).1,e.symm (rayParameterFrame.symm c).2)
  let D : Set SpaceModel := {c | (rayParameterFrame.symm c).2 ∈ e.target}
  let U := H.openRayParameters x₀ hR t
  have hD : IsOpen D :=
    (isOpen_extChartAt_target a).preimage (continuous_snd.comp rayParameterFrame.symm.continuous)
  have hU : MeasurableSet U := H.openRayParameters_measurable (x₀:=x₀) hs
  have hJ : ContinuousOn J D :=
    (continuous_fst.comp rayParameterFrame.symm.continuous).continuousOn.prodMk
      ((continuousOn_extChartAt_symm a).comp
        (continuous_snd.comp rayParameterFrame.symm.continuous).continuousOn (fun _ hx => hx))
  let NB : Set U := (fun b : U => H.sphereRayEndpoint R t b.val) ⁻¹' W
  have hNB : MeasurableSet NB := hW.preimage (sphereRayEndpoint_measurableOn_open hs)
  have hB : MeasurableSet ((Subtype.val : U → ℝ × ActualEndUnitSphere) '' NB) :=
    (MeasurableEmbedding.subtype_coe hU).measurableSet_image' hNB
  have hh : Measurable (fun c : D => J c.val) :=
    (continuousOn_iff_continuous_domRestrict.mp hJ).measurable
  let L : Set D := (fun c : D => J c.val) ⁻¹' ((Subtype.val : U → ℝ × ActualEndUnitSphere) '' NB)
  have hL : MeasurableSet L := hB.preimage hh
  have hReal := (MeasurableEmbedding.subtype_coe hD.measurableSet).measurableSet_image' hL
  convert hReal using 1
  ext c
  change (_ ∧ J c ∈ U ∧ H.sphereRayEndpoint R t (J c) ∈ W) ↔ c ∈ (Subtype.val : D → SpaceModel) '' L
  constructor
  · rintro ⟨hc,hU',hW'⟩
    exact ⟨⟨c,hc⟩,⟨⟨J c,hU'⟩,hW',rfl⟩,rfl⟩
  · rintro ⟨⟨c,hc⟩,⟨⟨v,hv⟩,hW',he⟩,rfl⟩
    change v = J c at he
    exact ⟨hc,he ▸ hv,he ▸ hW'⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_openParameters_measurable
