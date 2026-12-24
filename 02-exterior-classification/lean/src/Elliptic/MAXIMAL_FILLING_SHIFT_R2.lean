import TOD4_GRAPH_MEAN_CURVATURE_R8
import Mathlib.Tactic.Linarith

/-! The original closed-filling continuation from zero shift. The
timelike path transfer retains the same spatial projection and uses
only the stipulated time dilation, even when T itself is spacelike. -/
namespace EMClassification.Tod4
open Set
open scoped Matrix BigOperators Topology
open Filter
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def filledADMShiftPair (A : ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ) (Z : E)
    (s : ℝ) (U W : ℝ × E) : ℝ :=
  -(A^2 * U.1 * W.1) + h (U.2+(s*U.1) • Z) (W.2+(s*W.1) • Z)

def dilatedTravelTangent (s : ℝ) (U : ℝ × E) : ℝ × E := (U.1/s,U.2)

theorem filledShift_dilate_preserves_timelike_path
    (A : ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ) (Z : E) (s : ℝ) (U : ℝ × E)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hU : 0 < U.1)
    (htimelike : filledADMShiftPair A h Z 1 U U < 0) :
    0 < (dilatedTravelTangent s U).1 ∧
      (dilatedTravelTangent s U).2 = U.2 ∧
      filledADMShiftPair A h Z s (dilatedTravelTangent s U) (dilatedTravelTangent s U) < 0 := by
  have hQ : U.1 ≤ U.1/s := by
    exact (le_div_iff₀ hs).mpr (mul_le_of_le_one_right hU.le hs₁)
  have hQ₂ : U.1^2 ≤ (U.1/s)^2 := (sq_le_sq₀ hU.le (div_nonneg hU.le hs.le)).mpr hQ
  have hsU : s*(U.1/s)=U.1 := by field_simp
  refine ⟨div_pos hU hs,rfl,?_⟩
  have hbound : filledADMShiftPair A h Z s (dilatedTravelTangent s U) (dilatedTravelTangent s U) ≤
      filledADMShiftPair A h Z 1 U U := by
    simp only [filledADMShiftPair,dilatedTravelTangent,hsU,one_mul]
    have h := mul_le_mul_of_nonneg_left hQ₂ (sq_nonneg A)
    nlinarith only [h]
  exact hbound.trans_lt htimelike

theorem fixedFilling_smallShift_temporal_vertical
    (A a M : ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ) (Z : E) (s : ℝ)
    (ha : 0 < a) (hA : a ≤ A) (hZ : h Z Z ≤ M)
    (hsM : s^2*M < a^2) :
    filledADMShiftPair A h Z s (1,0) (1,0) < 0 := by
  have hAsq : a^2 ≤ A^2 := (sq_le_sq₀ ha.le (ha.le.trans hA)).mpr hA
  have hz : s^2 * h Z Z < A^2 :=
    (mul_le_mul_of_nonneg_left hZ (sq_nonneg s)).trans_lt (hsM.trans_le hAsq)
  simp only [filledADMShiftPair,mul_one,zero_add,map_smul,smul_apply,smul_eq_mul]
  nlinarith only [hz]

theorem fixedFilling_static_slice_is_maximal
    (G : Cov2) (x : SpaceTimeModel)
    (hG : MetricJetAt G x) (hsym : (G x).transpose = G x) (hneg : (G x).det < 0)
    (hInv : MetricJetAt (fun y => (G y)⁻¹) x)
    (hQ : 0 < -((G x)⁻¹) 0 0)
    (hTime : ∀ᶠ t : ℝ in 𝓝 0, G (normChartLine x (eAxis 0) t) = G x)
    (hCross : ∀ᶠ y in 𝓝 x, ∀ i : Ix3, ((G y)⁻¹) i.succ 0 = 0) :
    chartVectorDivergence G (stationaryGraphNormalCoord G (fun _ _ => 0)) x = 0 := by
  let p : GraphSlopeField := fun _ _ => 0
  have hP : 0 < stationaryGraphPressure G p x := by
    simpa [stationaryGraphPressure,p] using hQ
  have hz (i : Ix3) : chartPartial (fun y => stationaryGraphSpatialFlux G p y i) x i.succ = 0 := by
    have he : (fun y => stationaryGraphSpatialFlux G p y i) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hCross] with y hy
      simp [stationaryGraphSpatialFlux,stationaryGraphNormalCoord,p,hy i]
    unfold chartPartial
    rw [he.fderiv_eq]
    simp
  change chartVectorDivergence G (stationaryGraphNormalCoord G p) x = 0
  rw [stationaryGraphMeanCurvature_reads_actual_spatialDiv G p x hG hsym hneg hInv
    (fun _ => differentiableAt_const _) hP (hTime.mono (fun _ h=>⟨h,rfl⟩))]
  simp only [hz,Finset.sum_const_zero,zero_div]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.filledShift_dilate_preserves_timelike_path
#print axioms EMClassification.Tod4.fixedFilling_smallShift_temporal_vertical
#print axioms EMClassification.Tod4.fixedFilling_static_slice_is_maximal
