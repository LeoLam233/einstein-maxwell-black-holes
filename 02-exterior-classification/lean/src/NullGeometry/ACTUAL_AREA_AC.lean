import TOD6_ACTUAL_AC_POSITIVE_GERM_R2
import NULL_AREA_AC_ZERO_GERM_R4
import NULL_AREA_ACTUAL_LABEL_AREA_MONOTONE

open Set Filter Function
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
open ActualSphereRay
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Actual normalized screen area is absolutely continuous on the
entire admitted closed parameter interval, including a finite
terminal cut and any focal zeros. -/
theorem actualBeam_normalizedArea_AC {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t r : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere) (z : LabelPlane)
    (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (had : H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm z) r) :
    let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
    let D := fun u => canonicalPositionGram H R t u ((extChartAt LabelPlaneModel a).symm z) (W 0) (W 1)
    AbsolutelyContinuousOnInterval (normalizedRayArea D) 0 r := by
  let A := (extChartAt LabelPlaneModel a).symm z
  let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
  let D := fun u => canonicalPositionGram H R t u A (W 0) (W 1)
  obtain ⟨E,ht,ha,k,f,hShot⟩ := had
  have hEA : writtenSphereLabel a z = E.final.val :=
    congrArg Subtype.val ha.symm
  have hArea := hShot.actualLabelArea_monotone hs a z hz hEA
  have h₀ : 0 < D 0 := by
    have h' := hArea.2.1
    rw [ht,ha] at h'
    exact h'
  have hRpos := hShot.pos
  apply rayArea_ac_from_local_abs
  intro s hs'
  have hsR : s ∈ Icc 0 r := by rwa [← uIcc_of_le hRpos.le]
  rcases hsR.1.eq_or_lt with he | hp
  · subst s
    have hW (i : Fin 2) : inner ℝ E.final.val (W i) = 0 := by
      rw [← hEA]
      exact writtenSphereLabel_deriv_tangent a hz (labelAxis i)
    have hDE : 0 < canonicalPositionGram H R E.time 0 E.final (W 0) (W 1) := by
      rw [ht,ha]
      exact h₀
    obtain ⟨J,hJ,hEq⟩ := E.normalizedArea_zero_germ hs (hW 0) (hW 1) hDE
    refine ⟨J,hJ,?_⟩
    have hsub : uIcc (0:ℝ) r ⊆ Ici 0 := by
      rw [uIcc_of_le hRpos.le]
      exact fun _ hx => hx.1
    have hE' := hEq.filter_mono (nhdsWithin_mono 0 hsub)
    rw [ht,ha] at hE'
    exact hE'
  · obtain ⟨J,hJ,hEq⟩ := H.actualBeam_area_positive_germ hs a z hz
      (show H.admittedRay x₀ hR t A r from ⟨E,ht,ha,k,f,hShot⟩) hp hsR.2
    let d := Real.sqrt (D 0)
    have hd : 0 < d := Real.sqrt_pos.mpr h₀
    refine ⟨fun u => J u / d,hJ.div contDiffAt_const hd.ne',?_⟩
    filter_upwards [hEq] with u hu
    change Real.sqrt (D u) / d = ‖J u / d‖
    rw [norm_div,Real.norm_eq_abs d,abs_of_pos hd,hu]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeam_normalizedArea_AC
