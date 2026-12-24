import NULL_AREA_ACTUAL_BEAM_BOX_BOREL_R3
import NULL_AREA_TERMINAL_IMAGE_R2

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

/-- Actual finite-cut parameters in the physical affine and
stereographic coordinates are Lebesgue-null. This argument does
not infer measurability of the admitted endpoint witness. -/
theorem actualBeamBox_terminalParameters_null {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere) :
    volume {c : SpaceModel |
      let b := rayParameterFrame.symm c
      let e := extChartAt LabelPlaneModel a
      b.2 ∈ e.target ∧ H.admittedRay x₀ hR t (e.symm b.2) b.1 ∧
        (b.1,e.symm b.2) ∉ H.openRayParameters x₀ hR t} = 0 := by
  let e := extChartAt LabelPlaneModel a
  let c : LabelPlane → ℝ := fun z => (H.physicalRayCut x₀ hR t (e.symm z)).toReal
  let N : Set (LabelPlane × ℝ) := {b | b.1 ∈ e.target ∧ b.2 = c b.1}
  let W : Set (LabelPlane × ℝ) := {b | b.1 ∈ e.target}
  have hW : IsOpen W := (isOpen_extChartAt_target a).preimage continuous_fst
  have hc : Measurable (fun b : W => c b.val.1) := by
    have hE : Continuous (fun b : W => e.symm b.val.1) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_extChartAt_symm a).comp continuous_fst.continuousOn (fun _ hb => hb))
    exact (ENNReal.measurable_toReal.comp (physicalRayCut_measurable hs)).comp hE.measurable
  let A : Set W := {b | b.val.2 = c b.val.1}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_snd.comp measurable_subtype_coe) hc
  have hEq : Subtype.val '' A = N := by
    ext b
    constructor
    · rintro ⟨⟨b,hb⟩,he,rfl⟩
      exact ⟨hb,he⟩
    · rintro ⟨hb,he⟩
      exact ⟨⟨b,hb⟩,he,rfl⟩
  have hN : MeasurableSet N := by
    rw [← hEq]
    exact (MeasurableEmbedding.subtype_coe hW.measurableSet).measurableSet_image' hA
  have hz : ((volume : Measure LabelPlane).prod (volume : Measure ℝ)) N = 0 := by
    rw [Measure.prod_apply hN]
    have h (y : LabelPlane) : volume ((Prod.mk y) ⁻¹' N) = 0 :=
      measure_mono_null (fun r hr => hr.2) (show volume ({c y} : Set ℝ) = 0 from Real.volume_singleton)
    simp only [h,lintegral_zero]
  let f : SpaceModel → LabelPlane × ℝ := fun u => ((rayParameterFrame.symm u).2,(rayParameterFrame.symm u).1)
  have hSwap : MeasurePreserving (MeasurableEquiv.prodComm : (ℝ × LabelPlane) ≃ᵐ (LabelPlane × ℝ))
      ((volume : Measure ℝ).prod (volume : Measure LabelPlane))
      ((volume : Measure LabelPlane).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  have hF : MeasurePreserving f volume ((volume : Measure LabelPlane).prod (volume : Measure ℝ)) :=
    by
      have h := rayParameterFrame_symm_measurePreserving
      refine ⟨hSwap.measurable.comp h.measurable,?_⟩
      change Measure.map ((MeasurableEquiv.prodComm : (ℝ × LabelPlane) ≃ᵐ (LabelPlane × ℝ)) ∘
        (rayParameterFrame.symm : SpaceModel → ℝ × LabelPlane)) volume = _
      rw [← Measure.map_map hSwap.measurable h.measurable,h.map_eq]
      exact hSwap.map_eq
  have hpre : volume (f ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hF.measurable hN,hF.map_eq,hz]
  apply measure_mono_null _ hpre
  intro d hd
  refine ⟨hd.1,?_⟩
  rcases admittedRay_open_or_cut hs hd.2.1 with hopen | hcut
  · exact False.elim (hd.2.2 ⟨admittedRay_pos hd.2.1,hopen⟩)
  · exact hcut.2

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_terminalParameters_null
