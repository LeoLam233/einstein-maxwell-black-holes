import NULL_AREA_SPHERE_TRUE_DENSITY_R2
import NULL_AREA_ANY_LABEL_GRAM_R2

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

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

theorem raySphereDensity_positive (hs : H.GoodSphere R) (a : ActualEndUnitSphere)
    (t : ℝ) {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target) :
    0 < H.raySphereDensity (R:=R) a t z := by
  let b := (extChartAt LabelPlaneModel a).symm z
  let u := R • b.val
  let x := H.tailSweep (t,u)
  let J := H.tailSpatial t u
  let D := fderiv ℝ (writtenSphereLabel a) z
  let B := H.g x
  let B' : SpaceModel →L[ℝ] SpaceModel →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ J).comp (B.comp J)
  let W (i : Fin 2) : SpaceModel := R • D (labelAxis i)
  have hB (v w : SpaceModel) : B' v w = B (J v) (J w) := rfl
  have hSym (v w : SpaceModel) : B' v w = B' w v := by
    rw [hB,hB]
    exact actualMetric_symmetry H.g H.lorentz x _ _
  have hPos (v : SpaceModel) (hv : v ≠ 0) : 0 < B' v v := by
    rw [hB]
    exact (mul_pos (by norm_num : (0:ℝ) < 1/2) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      ((hs.translated_frame b t x rfl).lower v)
  have hn := (H.actualSphereRadius_pos hs.far).ne'
  have hd : Injective D := writtenSphereLabel_deriv_injective a hz
  have h0 : labelAxis 0 ≠ 0 := by
    intro h
    have h' := congrArg (fun v : LabelPlane => v 0) h
    simp [labelAxis] at h'
  have h01 (c : ℝ) : labelAxis 1-c • labelAxis 0 ≠ 0 := by
    intro h
    have h' := congrArg (fun v : LabelPlane => v 1) h
    simp [labelAxis] at h'
  have hW0 : W 0 ≠ 0 := smul_ne_zero hn (fun hv => h0 (hd (hv.trans D.map_zero.symm)))
  have hW1 (r : ℝ) : W 1-r • W 0 ≠ 0 := by
    change R • D (labelAxis 1)-r • (R • D (labelAxis 0)) ≠ 0
    rw [smul_comm r R (D (labelAxis 0)),← smul_sub,← map_smul,← map_sub]
    exact smul_ne_zero hn (fun hv => h01 r (hd (hv.trans D.map_zero.symm)))
  exact Real.sqrt_pos.mpr (rayGramDet_positive_of_residual B' hSym hPos hW0 hW1)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.raySphereDensity_positive
