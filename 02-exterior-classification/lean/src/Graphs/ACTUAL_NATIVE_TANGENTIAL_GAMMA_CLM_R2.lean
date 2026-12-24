import TOD4_GRAPH_ACTUAL_NATIVE_BUNDLED_INDUCED_METRIC_R6
import TOD4_HORIZONTAL_ACTUAL_QUADRATIC_NORMAL_CHART_R5

/-! The intrinsic connection used in the genuine quadratic
normal chart is a bilinear map from the same immersion and
ambient Christoffel. Its metric compatibility is inherited
from that actual immersion's Koszul covariant acceleration. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphNativeTangentialProjection
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (x : SpaceModel) : SpaceTimeModel→L[ℝ]SpaceModel :=
  let J := fderiv ℝ j x
  let h := actualGraphImmersionNativeH G j x
  ∑ i : Ix3,∑ k : Ix3,((h⁻¹) i k) •
    ((chartB G (j x) (J (endUnitAxis k))).smulRight (endUnitAxis i))

def actualGraphNativeBundledGamma
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (x : SpaceModel) : HorizontalSpatialConnection :=
  (ContinuousLinearMap.compL ℝ SpaceModel SpaceTimeModel SpaceModel
    (actualGraphNativeTangentialProjection G j x)).comp (immersionSecond G j x)

theorem actualGraph_native_tangential_projection_is_same_on_tangent
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (x v : SpaceModel)
    (hd : IsUnit (actualGraphImmersionNativeH G j x).det) :
    actualGraphNativeTangentialProjection G j x (fderiv ℝ j x v)=v := by
  let h := actualGraphImmersionNativeH G j x
  let J := fderiv ℝ j x
  let q := fun k : Ix3=>chartB G (j x) (J (endUnitAxis k)) (J v)
  have e : q=h.mulVec (fun k=>v k) := by
    funext k
    have K := norm_cut_true_metric_all_slots G j (actualGraphImmersionNativeH G j)
      x (endUnitAxis k) v (fun _ _=>rfl)
    rw [norm_endPair_axis_left] at K
    exact K.symm
  have D : h⁻¹.mulVec q=(fun i=>v i) := by
    rw [e,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hd,Matrix.one_mulVec]
  change actualGraphNativeTangentialProjection G j x (J v)=v
  calc
    _=∑ i : Ix3,(h⁻¹.mulVec q i) • endUnitAxis i := by
      unfold actualGraphNativeTangentialProjection
      simp only [_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ k : Ix3,((h⁻¹) i k) • (q k • endUnitAxis i))=
        (∑ k : Ix3,((h⁻¹) i k)*q k) • endUnitAxis i
      simp only [Finset.sum_smul,smul_smul]
    _=v := by rw [D]; exact sum_smul_endUnitAxis v

theorem actualGraph_native_tangential_projection_kills_same_normal
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (O : ∀ v,chartB G (j x) (n x) (fderiv ℝ j x v)=0)
    (M : MetricConnectionAt G (j x)) :
    actualGraphNativeTangentialProjection G j x (n x)=0 := by
  unfold actualGraphNativeTangentialProjection
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    M.symm _ (n x),O,zero_smul,smul_zero,Finset.sum_const_zero]

theorem actualGraph_native_bundled_Gamma_is_true_intrinsic
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x a b : SpaceModel)
    (Q : MetricJetAt G (j x)) (M : MetricConnectionAt G (j x))
    (J : ContDiffAt ℝ (1+1) j x)
    (U : chartB G (j x) (n x) (n x)= -1)
    (O : ∀ v,chartB G (j x) (n x) (fderiv ℝ j x v)=0)
    (ng : ∀ v,(∀ w,chartB G (j x) w v=0)→v=0)
    (hd : IsUnit (actualGraphImmersionNativeH G j x).det) :
    actualGraphNativeBundledGamma G j x a b=normCutIntrinsicGamma (actualGraphImmersionNativeH G j) x a b := by
  let h := actualGraphImmersionNativeH G j
  let K := actualGraphImmersionNativeK G j n
  have R := norm_cut_same_h_K_shape_split G j n h K x a b M Q J
    (fun _ _=>rfl) (fun _ _=>rfl)
    (fun d u v=>actualGraph_immersion_same_metric_differential G j x d u v Q J) U O ng hd
  change actualGraphNativeTangentialProjection G j x (immersionSecond G j x a b)=_
  rw [R,map_add,map_smul,actualGraph_native_tangential_projection_is_same_on_tangent _ _ _ _ hd,
    actualGraph_native_tangential_projection_kills_same_normal G j n x O M,smul_zero,add_zero]

theorem actualGraph_native_bundled_Gamma_symmetric_and_compatible
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (Q : MetricJetAt G (j x)) (M : MetricConnectionAt G (j x))
    (J : ContDiffAt ℝ (1+1) j x)
    (U : chartB G (j x) (n x) (n x)= -1)
    (O : ∀ v,chartB G (j x) (n x) (fderiv ℝ j x v)=0)
    (ng : ∀ v,(∀ w,chartB G (j x) w v=0)→v=0)
    (hd : IsUnit (actualGraphImmersionNativeH G j x).det) :
    let Γ := actualGraphNativeBundledGamma G j x
    let h := actualGraphNativeInducedMetricCLM G j
    (∀ a b,Γ a b=Γ b a) ∧
    ∀ d a b,fderiv ℝ h x d a b=h x (Γ d a) b+h x a (Γ d b) := by
  intro Γ h
  refine ⟨?_,?_⟩
  · intro a b
    change actualGraphNativeTangentialProjection G j x (immersionSecond G j x a b)=
      actualGraphNativeTangentialProjection G j x (immersionSecond G j x b a)
    rw [norm_cut_real_ambient_second_symm G j x a b M J]
  intro d a b
  rw [actualGraph_native_induced_metricCLM_true_derivative G j x d a b Q J]
  have R (a b : SpaceModel) := norm_cut_same_h_K_shape_split G j n
    (actualGraphImmersionNativeH G j) (actualGraphImmersionNativeK G j n) x a b M Q J
    (fun _ _=>rfl) (fun _ _=>rfl)
    (fun d u v=>actualGraph_immersion_same_metric_differential G j x d u v Q J) U O ng hd
  have ΓR (a b : SpaceModel) : Γ a b=normCutIntrinsicGamma (actualGraphImmersionNativeH G j) x a b :=
    actualGraph_native_bundled_Gamma_is_true_intrinsic G j n x a b Q M J U O ng hd
  rw [norm_cut_real_metric_compatibility G j x d a b M Q J,R d a,R d b,
    ΓR d a,ΓR d b]
  change chartB G (j x) _ (fderiv ℝ j x b)+chartB G (j x) (fderiv ℝ j x a) _=_
  rw [map_add,_root_.add_apply,map_smul,_root_.smul_apply,O,smul_zero,add_zero,
    map_add,map_smul,M.symm (fderiv ℝ j x a) (n x),O,smul_zero,add_zero]
  simp only [h,actualGraph_native_induced_metricCLM_reads_true_immersion,immersionMetric]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_native_tangential_projection_is_same_on_tangent
#print axioms EMClassification.Tod4.actualGraph_native_tangential_projection_kills_same_normal
#print axioms EMClassification.Tod4.actualGraph_native_bundled_Gamma_is_true_intrinsic
#print axioms EMClassification.Tod4.actualGraph_native_bundled_Gamma_symmetric_and_compatible