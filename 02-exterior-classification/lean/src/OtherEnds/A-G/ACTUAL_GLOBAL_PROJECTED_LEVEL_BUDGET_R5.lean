import TOD6_OTHER_END_ACTUAL_PROJECTED_LEVEL_COVERED_BY_LABELS_R4
import TOD6_OTHER_END_ACTUAL_GLOBAL_SPHERE_DISJOINT_AREA_PRICE_R2
import TOD6_OTHER_END_ACTUAL_WRITTEN_PIECE_CHARGES_SPHERE_MEASURE_R3
open Set Filter Function MeasureTheory
open scoped Topology Manifold ENNReal
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time : ℝ}

/-- The true projected level is charged once to the finite original
sphere measure. The outstanding input to this theorem is local
analytic identification of the SAME physical hit map and its Jacobian. -/
theorem other_end_actual_projected_level_global_sphere_budget
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (hs : H.GoodSphere R) (P : SpaceModel →L[ℝ] LabelPlane)
    (T : Set M) (hSub : T ⊆ range H.cut.inclusion) (A : Set SpaceModel)
    (hA : ∀ x ∈ A, E.R₀ < ‖x‖ ∧ E.ι x ∈ T ∧
      ∃ t a, H.admittedRay x₀ hR time a t ∧ H.sphereRayEndpoint R time (t,a) = E.ι x)
    (ν : Measure ActualEndUnitSphere)
    (hν : ∀ a : ActualEndUnitSphere, ν.restrict (extChartAt LabelPlaneModel a).source =
      (H.actualSphereLocalArea R a).restrict (extChartAt LabelPlaneModel a).source)
    (hD : MeasurableSet (H.otherEndActualHitSphereLabels x₀ hR time T))
    (hLoc : ∀ a ∈ H.otherEndActualHitSphereLabels x₀ hR time T,
      ∃ U : Set ActualEndUnitSphere, IsOpen U ∧ a ∈ U ∧
        U ⊆ (extChartAt LabelPlaneModel a).source ∧
        ∃ (X : LabelPlane → LabelPlane) (DX : LabelPlane → LabelPlane →L[ℝ] LabelPlane),
          (∀ b ∈ (H.otherEndActualHitSphereLabels x₀ hR time T) ∩ U,
            P (otherEndActualOriginalEndCoordinate E (otherEndActualTargetHit (H:=H)
              (x₀:=x₀) (hR:=hR) (time:=time) T b)) = X (extChartAt LabelPlaneModel a b)) ∧
          (∀ z ∈ (extChartAt LabelPlaneModel a) '' ((H.otherEndActualHitSphereLabels x₀ hR time T) ∩ U),
            HasFDerivAt X (DX z) z ∧ |(DX z).det| ≤ 2 * H.raySphereDensity (R:=R) a time z)) :
    volume (P '' A) ≤ ENNReal.ofReal 2 * ν Set.univ := by
  let D := H.otherEndActualHitSphereLabels x₀ hR time T
  let F := fun a => P (otherEndActualOriginalEndCoordinate E
    (otherEndActualTargetHit (H:=H) (x₀:=x₀) (hR:=hR) (time:=time) T a))
  have hCover : P '' A ⊆ F '' D :=
    other_end_original_projected_arrival_level_covered_by_actual_labels
      (H:=H) E hs P T hSub A hA
  have hPrice : volume (F '' D) ≤ ENNReal.ofReal 2 * ν D := by
    apply other_end_same_hit_map_area_from_actual_local_label_prices D hD ν volume F
      (ENNReal.ofReal 2)
    intro a ha
    obtain ⟨U,hU,haU,hUv,X,DX,hEq,hDX⟩ := hLoc a ha
    refine ⟨U,hU,haU,fun J hJ hSubJ => ?_⟩
    have hJ' : J ⊆ (extChartAt LabelPlaneModel a).source := fun b hb => hUv (hSubJ hb).2
    have hI : (extChartAt LabelPlaneModel a) '' J ⊆ (extChartAt LabelPlaneModel a) '' (D ∩ U) :=
      image_mono hSubJ
    exact H.other_end_physical_written_label_piece_pays_actual_sphere_measure hs ν hν a time
      J hJ hJ' F X (fun b hb => hEq b (hSubJ hb)) DX
      (fun z hz => (hDX z (hI hz)).1.hasFDerivWithinAt)
      2 (by norm_num) (fun z hz => (hDX z (hI hz)).2)
  refine ((measure_mono hCover).trans hPrice).trans ?_
  have hDle : ν D ≤ ν Set.univ := measure_mono (subset_univ D)
  gcongr

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_projected_level_global_sphere_budget

