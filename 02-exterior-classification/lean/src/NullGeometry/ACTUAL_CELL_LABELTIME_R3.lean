import NULL_AREA_ACTUAL_OPEN_CELL
import TOD6_AFFINE_LABELTIME_RESTRICT_R3
import NULL_AREA_REGULAR_IMAGE_BOREL_R3
import NULL_AREA_ACTUAL_LORENTZ_MEASURE_R3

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
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- A whole genuine chart cell is precisely the product region of
its actual label image, restricted by the actual open ray fibre,
with no added condition on the flow endpoint. -/
theorem actualBeamBox_openCell_labelCoordinates {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t : ℝ} (a : ActualEndUnitSphere) {C : Set ActualEndUnitSphere}
    (hC : C ⊆ (extChartAt LabelPlaneModel a).source) (c : SpaceModel) :
    let e := extChartAt LabelPlaneModel a
    let z := rayParameterFrame.symm c
    c ∈ H.actualBeamBox_openCell (x₀:=x₀) hR t a C univ ↔
      z.2 ∈ e '' C ∧ (z.1,e.symm z.2) ∈ H.openRayParameters x₀ hR t := by
  let e := extChartAt LabelPlaneModel a
  let z := rayParameterFrame.symm c
  constructor
  · intro h
    have hEq : e (e.symm z.2) = z.2 := e.right_inv h.1
    exact ⟨⟨e.symm z.2,h.2.2.2,hEq⟩,h.2.1⟩
  · rintro ⟨⟨y,hy,he⟩,hOpen⟩
    have hT : z.2 ∈ e.target := by rw [← he]; exact e.map_source (hC hy)
    have hCy : e.symm z.2 ∈ C := by rw [← he,e.left_inv (hC hy)]; exact hy
    exact ⟨hT,hOpen,mem_univ _,hCy⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- Convert a signed whole-cell integral into label-time Fubini
with the true open-fibre indicator. The equivalence preserves
absolute integrability before any almost-everywhere fibre assertion. -/
theorem actualBeamBox_openCell_labelTime {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere) {C : Set ActualEndUnitSphere}
    (hCm : MeasurableSet C) (hC : C ⊆ (extChartAt LabelPlaneModel a).source)
    (f : LabelPlane × ℝ → ℝ) :
    let e := extChartAt LabelPlaneModel a
    let E := fun c : SpaceModel => ((rayParameterFrame.symm c).2,(rayParameterFrame.symm c).1)
    let A := e '' C
    let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C univ
    let J := fun z : LabelPlane => {s : ℝ | (s,e.symm z) ∈ H.openRayParameters x₀ hR t}
    let g := fun p : LabelPlane × ℝ => (J p.1).indicator (fun s => f (p.1,s)) p.2
    let ν := (volume : Measure LabelPlane).restrict A
    (IntegrableOn (f ∘ E) D ↔ Integrable g (ν.prod volume)) ∧
    (∫ c in D, f (E c)) = ∫ p, g p ∂ν.prod volume := by
  classical
  let e := extChartAt LabelPlaneModel a
  let E := fun c : SpaceModel => ((rayParameterFrame.symm c).2,(rayParameterFrame.symm c).1)
  let A := e '' C
  let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C univ
  let J := fun z : LabelPlane => {s : ℝ | (s,e.symm z) ∈ H.openRayParameters x₀ hR t}
  let g := fun p : LabelPlane × ℝ => (J p.1).indicator (fun s => f (p.1,s)) p.2
  let D' := E ⁻¹' (A ×ˢ (univ : Set ℝ))
  have hA : MeasurableSet A := nullArea_regular_image_borel (nullAreaRealExtOpenChart a) hCm hC
  have hD : MeasurableSet D := H.actualBeamBox_openCell_measurable hs a hCm MeasurableSet.univ
  have hE : Measurable E := (continuous_snd.comp rayParameterFrame.symm.continuous).measurable.prodMk
    (continuous_fst.comp rayParameterFrame.symm.continuous).measurable
  have hD' : MeasurableSet D' := (hA.prod MeasurableSet.univ).preimage hE
  have hSets (c : SpaceModel) : c ∈ D ↔ c ∈ D' ∧ (E c).2 ∈ J (E c).1 := by
    have h := H.actualBeamBox_openCell_labelCoordinates (x₀:=x₀) (hR:=hR) (t:=t) a hC c
    refine ⟨fun hc => ⟨⟨(h.mp hc).1,mem_univ _⟩,(h.mp hc).2⟩,?_⟩
    intro hc
    exact h.mpr ⟨hc.1.1,hc.2⟩
  have hInd : D.indicator (f ∘ E) = D'.indicator (g ∘ E) := by
    funext c
    by_cases h : c ∈ D'
    · rw [indicator_of_mem h]
      change D.indicator (f ∘ E) c = (J (E c).1).indicator (fun s => f ((E c).1,s)) (E c).2
      by_cases hJ : (E c).2 ∈ J (E c).1
      · rw [indicator_of_mem ((hSets c).mpr ⟨h,hJ⟩),indicator_of_mem hJ]
        rfl
      · rw [indicator_of_notMem (fun hn => hJ ((hSets c).mp hn).2),indicator_of_notMem hJ]
    · rw [indicator_of_notMem h,indicator_of_notMem (fun hn => h ((hSets c).mp hn).1)]
  obtain ⟨hI,hInt⟩ := nullArea_affineLabelTime_restrict A hA g
  change (IntegrableOn (f ∘ E) D ↔ _) ∧ (∫ c in D, f (E c)) = _
  change (IntegrableOn (g ∘ E) D' ↔ _) at hI
  change (∫ c in D', g (E c)) = _ at hInt
  refine ⟨?_,?_⟩
  · rw [← integrable_indicator_iff hD,hInd,integrable_indicator_iff hD',hI]
  · rw [← integral_indicator hD]
    change (∫ c, D.indicator (f ∘ E) c) = _
    rw [hInd,integral_indicator hD']
    exact hInt

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_openCell_labelCoordinates
#print axioms EMClassification.ClassificationInput.actualBeamBox_openCell_labelTime
