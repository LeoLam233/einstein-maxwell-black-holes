import TOD2_REALIZATION_MP_TRUE_NATIVE_METRIC_FIRST_JET_R10

/-! The true four-dimensional MP Christoffel built from
the actual metric, its actual first coordinate derivative,
and its actual inverse is the static explicit connection. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4750
set_option maxHeartbeats 4200000

theorem norm_MP_explicit_static_connection_is_native_rows
    (H:ℝ) (h:H≠0) (u:MPIndex→ℝ) (k i j:Ix4) :
    ((∑b:Ix4,mpStaticNativeInverse H k b*
      (mpNativeMetricDerivativeRow H u i b j+mpNativeMetricDerivativeRow H u j b i-
        mpNativeMetricDerivativeRow H u b i j))/2)=
      mpStaticFullGamma ((H⁻¹)^4) u k i j := by
  have E (k:Ix4) :
      (∑b:Ix4,mpStaticNativeInverse H k b*
        (mpNativeMetricDerivativeRow H u i b j+mpNativeMetricDerivativeRow H u j b i-
          mpNativeMetricDerivativeRow H u b i j))=
      (Fin.cases (-(H^2)) (fun _ :MPIndex=>(H^2)⁻¹) k)*
        (mpNativeMetricDerivativeRow H u i k j+mpNativeMetricDerivativeRow H u j k i-
          mpNativeMetricDerivativeRow H u k i j) := by
    unfold mpStaticNativeInverse
    simp [Matrix.diagonal_apply,ite_mul]
  rw [E]
  have eq (i j:MPIndex) : (if i=j then (1:ℝ) else 0)=mpStaticDelta i j := rfl
  have diag (i j:MPIndex) (C:ℝ) :
      (if i=j then C else 0)=C*mpStaticDelta i j := by
    rw [←eq i j,mul_ite,mul_one,mul_zero]
  refine Fin.cases ?_ (fun l=>?_) k <;> refine Fin.cases ?_ (fun a=>?_) i <;>
    refine Fin.cases ?_ (fun b=>?_) j
  all_goals
    simp [mpStaticFullGamma,mpNativeMetricDerivativeRow,Matrix.diagonal_apply,mpStaticConformalGamma,
      Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),diag]
  all_goals field_simp [h]

namespace MPCenters
variable {k:ℕ}

theorem actualMP_true_native_Christoffel_slot
    (P:MPCenters k) (z:SpaceTimeModel) (x:P.Exterior) (Z:normMPNativeSpatialProjection z=x.val)
    (a i j:Ix4) :
    christoffel P.actualMPFullNativeMetric z a i j=
      mpStaticFullGamma (((P.actualMPFullNativeH z)⁻¹)^4) (P.actualMPAmbientLogGradient x.val) a i j := by
  let H := P.actualMPFullNativeH z
  have pos : 0<H := by
    change 0<P.actualMPAmbientH (normMPNativeSpatialProjection z)
    rw [Z]
    exact P.actualMPAmbientH_pos x.val
  unfold christoffel
  have inv : (P.actualMPFullNativeMetric z)⁻¹=mpStaticNativeInverse H :=
    norm_MP_static_metric_inverse H pos.ne'
  simp_rw [inv,P.actualMP_true_native_metric_first_word z x Z]
  exact norm_MP_explicit_static_connection_is_native_rows H pos.ne' _ a i j

end MPCenters
end
end EMClassification
#print axioms EMClassification.norm_MP_explicit_static_connection_is_native_rows
#print axioms EMClassification.MPCenters.actualMP_true_native_Christoffel_slot
