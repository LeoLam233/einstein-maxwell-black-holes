import TOD4_GRAPH_ACTUAL_NATIVE_TANGENTIAL_GAMMA_CLM_R2
import TOD4_SCHAUDER_ACTUAL_CHOLESKY_COORDINATES

/-! Every actual positive induced h admits the native quadratic
normal coordinates used for the zero-lapse Jacobi equation.
Both pullback slots and the first jet refer to the same h. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_true_normal_rechart_has_actual_induced_metric_zero_jet
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (Q : MetricJetAt G (j x)) (M : MetricConnectionAt G (j x))
    (J : ContDiffAt ℝ (1+1) j x)
    (U : chartB G (j x) (n x) (n x)= -1)
    (O : ∀ v,chartB G (j x) (n x) (fderiv ℝ j x v)=0)
    (ng : ∀ v,(∀ w,chartB G (j x) w v=0)→v=0)
    (P : ∀ a : Tangent,a≠0→0<spinPhysicalQuadratic (actualGraphImmersionNativeH G j x) a) :
    ∃ I : SpaceModel≃L[ℝ]SpaceModel,
      let F := actualHorizontalNormalCoordinate x I (actualGraphNativeBundledGamma G j x)
      let h : SpatialCov2 := fun y i k=>actualGraphNativeInducedMetricCLM G j (F y)
        (fderiv ℝ F y (endUnitAxis i)) (fderiv ℝ F y (endUnitAxis k))
      F 0=x ∧ fderiv ℝ F 0=I.toContinuousLinearMap ∧ h 0=1 ∧
        ∀ i k v,fderiv ℝ (fun y=>h y i k) 0 v=0 := by
  let H := actualGraphImmersionNativeH G j x
  let K := actualSpinCoframe H
  have S (i k : Ix3) : H i k=H k i := M.symm _ _
  obtain ⟨HK,D⟩ := actual_spin_coframe_gram_positive H S P
  let V := K⁻¹
  have iu : IsUnit K.det := isUnit_iff_ne_zero.mpr D.ne'
  have hd : IsUnit H.det := by
    rw [←HK,Matrix.det_mul,Matrix.det_transpose]
    exact iu.mul iu
  have l : V*K=1 := Matrix.nonsing_inv_mul K iu
  have r : K*V=1 := Matrix.mul_nonsing_inv K iu
  have unit : V.transpose*H*V=1 := by
    rw [←HK,←Matrix.mul_assoc,←Matrix.transpose_mul,r,Matrix.transpose_one,Matrix.one_mul,r]
  let I := actualGraphMatrixCoordinateEquiv V K l r
  let Γ := actualGraphNativeBundledGamma G j x
  let F := actualHorizontalNormalCoordinate x I Γ
  let H' := actualGraphNativeInducedMetricCLM G j
  obtain ⟨T,C⟩ := actualGraph_native_bundled_Gamma_symmetric_and_compatible G j n x Q M J U O ng hd
  have F₀ : F 0=x := actualHorizontal_normal_coordinate_value_zero x I Γ
  have D₀ (v : SpaceModel) : fderiv ℝ F 0 v=I v := by
    rw [actualHorizontal_normal_coordinate_first x I Γ T]
    simp
  have E₀ : fderiv ℝ F 0=I.toContinuousLinearMap := ContinuousLinearMap.ext D₀
  refine ⟨I,F₀,E₀,?_,?_⟩
  · ext i k
    change H' (F 0) (fderiv ℝ F 0 (endUnitAxis i)) (fderiv ℝ F 0 (endUnitAxis k))=(1:Matrix Ix3 Ix3 ℝ) i k
    rw [F₀,D₀,D₀]
    change actualGraphNativeInducedMetricCLM G j x (I (endUnitAxis i)) (I (endUnitAxis k))=_
    rw [actualGraph_native_induced_metricCLM_reads_true_immersion G j x]
    have E : immersionMetric G j x (I (endUnitAxis i)) (I (endUnitAxis k))=
        endMatrixPair H (I (endUnitAxis i)) (I (endUnitAxis k)) :=
      (norm_cut_true_metric_all_slots G j (actualGraphImmersionNativeH G j) x _ _ (fun _ _=>rfl)).symm
    rw [E]
    have R : endMatrixPair H (I (endUnitAxis i)) (I (endUnitAxis k))=(V.transpose*H*V) i k := by
      simp only [endMatrixPair,Matrix.mul_apply,Matrix.transpose_apply]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>?_))
      have bi : (I (endUnitAxis i)).ofLp b=V b i :=
        actualGraph_matrixCoordinateEquiv_axis V K l r b i
      have ak : (I (endUnitAxis k)).ofLp a=V a k :=
        actualGraph_matrixCoordinateEquiv_axis V K l r a k
      rw [bi,ak]
      exact congrArg (fun p : ℝ=>p*V a k) (mul_comm (H b a) (V b i))
    exact R.trans (congrArg (fun M : Matrix Ix3 Ix3 ℝ=>M i k) unit)
  · intro i k v
    exact actualHorizontal_normal_pull_metric_derivative_zero H' x I Γ
      (actualGraph_native_induced_metricCLM_differentiable G j x Q J) T C (endUnitAxis i) (endUnitAxis k) v

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_normal_rechart_has_actual_induced_metric_zero_jet