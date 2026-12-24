import TOD6_ACTUAL_OPEN_CELL_SIGNED_FLUX_R2
import TOD6_RAY_PARTITION_SUM_R2
import TOD6_ACTUAL_RAY_TEST_SUPPORT

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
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

/-- Pull every compact graph cutoff back to the *same* original
sphere-label cell, extend it by zero there, and remove the finite
spacetime partition without losing absolute integrability. -/
theorem actualRay_label_remove_partition {ι : Type*}
    {x₀ : H.outside} {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) {C : Set ActualEndUnitSphere} (hC : MeasurableSet C)
    {φ : M → ℝ} (s : Finset ι) (w : ι → M → ℝ) (W : ι → Set M)
    (hW : ∀ i ∈ s, MeasurableSet (W i))
    (hSupp : ∀ i ∈ s, support (w i) ⊆ W i)
    (hPart : ∀ x ∈ tsupport φ, ∑ i ∈ s, w i x = 1)
    (hI : ∀ i ∈ s, IntegrableOn (H.actualBeamBox_cutoffCost R t a (w i) φ)
      (H.actualBeamBox_openCell (x₀:=x₀) hR t a C (W i))) :
    let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C univ
    let v := H.actualBeamBox_cutoffCost R t a 1 φ
    IntegrableOn v D ∧ (∫ c in D, v c) =
      ∑ i ∈ s, ∫ c in H.actualBeamBox_openCell (x₀:=x₀) hR t a C (W i),
        H.actualBeamBox_cutoffCost R t a (w i) φ c := by
  classical
  let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C univ
  let Di := fun i => H.actualBeamBox_openCell (x₀:=x₀) hR t a C (W i)
  let v := H.actualBeamBox_cutoffCost R t a 1 φ
  let ray := fun c : SpaceModel => H.sphereRayEndpoint R t ((rayParameterFrame.symm c).1,
    (extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm c).2)
  let k := fun i => H.actualBeamBox_cutoffCost R t a (w i) φ
  have hD : MeasurableSet D := H.actualBeamBox_openCell_measurable hs a hC MeasurableSet.univ
  have hx (i : ι) (c : SpaceModel) : k i c = w i (ray c) * v c := by
    unfold k v actualBeamBox_cutoffCost
    dsimp only [ray]
    simp only [Pi.one_apply,one_mul]
    ring
  have hd (i : ι) (hi : i ∈ s) : D.indicator (k i) = (Di i).indicator (k i) := by
    funext c
    by_cases hloc : c ∈ Di i
    · have hglob : c ∈ D := ⟨hloc.1,hloc.2.1,mem_univ _,hloc.2.2.2⟩
      rw [indicator_of_mem hloc,indicator_of_mem hglob]
    · by_cases hg : c ∈ D
      · have hOff : ray c ∉ W i := fun h => hloc ⟨hg.1,hg.2.1,h,hg.2.2.2⟩
        have h0 : w i (ray c) = 0 := by by_contra hn; exact hOff (hSupp i hi hn)
        rw [indicator_of_notMem hloc,indicator_of_mem hg,hx i c,h0,zero_mul]
      · rw [indicator_of_notMem hloc,indicator_of_notMem hg]
  have hFull (i : ι) (hi : i ∈ s) : IntegrableOn (k i) D := by
    rw [← integrable_indicator_iff hD,hd i hi,
      integrable_indicator_iff (H.actualBeamBox_openCell_measurable hs a hC (hW i hi))]
    exact hI i hi
  have hEq (i : ι) (hi : i ∈ s) : (∫ x in D, k i x) = ∫ x in Di i, k i x := by
    rw [← integral_indicator hD,hd i hi,integral_indicator (H.actualBeamBox_openCell_measurable hs a hC (hW i hi))]
  have hPart' (c : SpaceModel) (hc : c ∈ support (D.indicator v)) : ∑ i ∈ s, w i (ray c) = 1 := by
    have hIn : c ∈ D := by by_contra hn; exact hc (indicator_of_notMem hn _)
    have hN : v c ≠ 0 := by
      intro hn
      exact hc (by rw [indicator_of_mem hIn,hn])
    have hS : ray c ∈ tsupport φ := by
      by_contra hOff
      have had := physicalRayCut_open_admitted hs hIn.2.1.1 hIn.2.1.2
      have h0 := H.actualRayTest_deriv_zero_off_support hs a hIn.1 had φ hOff
      apply hN
      unfold v actualBeamBox_cutoffCost
      dsimp only
      exact mul_eq_zero.mpr (Or.inr h0)
    exact hPart _ hS
  have hRead (i : ι) : (fun c => w i (ray c) * D.indicator v c) = D.indicator (k i) := by
    funext c
    by_cases hb : c ∈ D
    · rw [indicator_of_mem hb,indicator_of_mem hb,hx i c]
    · rw [indicator_of_notMem hb,indicator_of_notMem hb,mul_zero]
  obtain ⟨hV,hSum⟩ := nullArea_rayPartition_integrable_sum volume s (fun i c => w i (ray c))
    (D.indicator v) hPart' (fun i hi => by rw [hRead i]; exact (hFull i hi).integrable_indicator hD)
  refine ⟨(integrable_indicator_iff hD).mp hV,?_⟩
  rw [integral_indicator hD] at hSum
  change (∫ c in D, v c) = _
  rw [hSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hRead i,integral_indicator hD,hEq i hi]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualRay_label_remove_partition
