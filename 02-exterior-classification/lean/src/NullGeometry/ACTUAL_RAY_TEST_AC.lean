import TOD6_ACTUAL_RAY_TEST_LOCAL_R2
import TOD6_TRACE_AC_LOCAL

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

theorem actualRayTest_AC {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t r : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere)
    {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (had : H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm z) r)
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) :
    AbsolutelyContinuousOnInterval (fun u => φ (H.sphereRayEndpoint R t
      (u,(extChartAt LabelPlaneModel a).symm z))) 0 r := by
  have hr := admittedRay_pos had
  apply nullArea_trace_AC_from_local
  intro u hu
  have hu' : u ∈ Icc 0 r := by rwa [← uIcc_of_le hr.le]
  rcases hu'.1.eq_or_lt with h₀ | hp
  · subst u
    obtain ⟨E,ht,ha,k,f,h⟩ := had
    obtain ⟨F,hF,hEq⟩ := ActualSphereRay.actualRayTest_zero_germ H E hs hφ
    have hsub : uIcc (0:ℝ) r ⊆ Ici 0 := by
      rw [uIcc_of_le hr.le]
      exact fun _ h => h.1
    have hg := hEq.filter_mono (nhdsWithin_mono 0 hsub)
    rw [ht,ha] at hg
    exact ⟨F,hF,hg⟩
  · exact ⟨_,H.actualRayTest_positive_smooth hs a hz (admittedRay_down hs had hp hu'.2) hφ,
      Filter.EventuallyEq.rfl⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualRayTest_AC
