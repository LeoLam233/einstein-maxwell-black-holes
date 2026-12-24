import C30RSeatHorizontalStationaryFlux

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

/-- For the s=1 section the original metric produces the true
four-dimensional divergence of its own unit normal from the recovered
native spatial flux. The shifted curvature parameter and the future
denominator bound f<1 are not used; that bound will instead be derived
*after* constructing this original graph. -/
theorem c30rTod5_the_unchanged_original_metric_reads_its_own_stationary_R11_spatial_flux_as_the_genuine_normal_divergence
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (w:SpaceModel→ℝ) (b:SpaceModel)
    (wd:DifferentiableAt ℝ w b) (dd:DifferentiableAt ℝ (fderiv ℝ w) b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b))
    (hp:0<stationaryGraphPressure (c30rSourceMetric D p) (c30rHeightSlope w) (c30rHeightPoint w b)) :
    let G:=c30rSourceMetric D p
    let z:=c30rHeightPoint w b
    (∀ i,DifferentiableAt ℝ (c30rPulledSpatialFlux G w i) b) ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope w)) z=
      (∑ i,fderiv ℝ (c30rPulledSpatialFlux G w i) b (endUnitAxis i))/chartVolumeDensity G z := by
  intro G z
  let f:=c30rHeightSlope w
  let F:=fun i:Ix3=>fun y=>stationaryGraphSpatialFlux G f y i
  have gm:DifferentiableAt ℝ G z:=((c30rOldDataDifferentiable D Q p z hz).fst :
    DifferentiableAt ℝ (c30rSourceMetric D p) z)
  have gd:MetricJetAt G z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp gm i) j
  have neg : (G z).det<0 := by
    let y:=c30rSourceRoom D p z
    let J:=mfderiv STModel STModel (c30rSourceRoom D p) z
    obtain ⟨A,frame⟩ := H.lorentz y
    let K : R4 := fun a i=>A (J (eAxis i)) a
    have mat : G z=K.transpose*ηLorentzFour*K := by
      ext i j
      change H.g y (J (eAxis i)) (J (eAxis j))=_
      rw [frame,actual_lorentz_normal_matrix,Matrix.mul_apply]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp [Matrix.mul_diagonal,lorentzSign,K]
      rfl
    have neq : (G z).det≠0 := (c30rPressure_forces_metric_nonsingular G f z hp).ne_zero
    have eq : (G z).det= -(K.det^2) := by
      rw [mat,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ηLorentzFour_det]
      ring
    exact lt_of_le_of_ne (eq.trans_le (neg_nonpos.mpr (sq_nonneg _))) neq
  have ins:MetricJetAt (fun y=>(G y)⁻¹) z:=nullArea_chartMetric_inverse_differentiableAt G gd neg.ne
  have bd:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have fd:DifferentiableAt ℝ f z:=(c30rPhysicalHeightHessianJet w z (bd.symm ▸ dd)).1
  have smooth (i:Ix3):DifferentiableAt ℝ (F i) z:=(chartVolume_differentiable G z gd neg).mul
    (stationaryGraphNormalCoord_differentiable G f z ins (differentiableAt_pi.mp fd) hp i.succ)
  have st:∀ᶠ t:ℝ in 𝓝 0,G (normChartLine z (eAxis 0) t)=G z ∧ f (normChartLine z (eAxis 0) t)=f z:=
    Eventually.of_forall (fun t=>⟨c30rSourceMetricFlow D p z hz t,c30rHeightSlopeIsStationary w z t⟩)
  have nil (i:Ix3):fderiv ℝ (F i) z (eAxis 0)=0:=by
    have eq:(F i)∘normChartLine z (eAxis 0)=ᶠ[𝓝 (0:ℝ)]fun _=>(F i) z:=by
      filter_upwards [st] with t ht
      dsimp only [Function.comp_apply,F,stationaryGraphSpatialFlux,chartVolumeDensity,stationaryGraphNormalCoord,stationaryGraphPressure]
      rw [ht.1,ht.2]
    exact (norm_chart_line_differentiates (F i) (eAxis 0) (smooth i)).unique (((hasDerivAt_const (0:ℝ) ((F i) z))).congr_of_eventuallyEq eq)
  have up:HasFDerivAt (c30rHeightPoint w) _ b:=actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp b (wd.hasFDerivAt.prodMk (hasFDerivAt_id b))
  have p₁ (i:Ix3):fderiv ℝ (c30rPulledSpatialFlux G w i) b (endUnitAxis i)=chartPartial (F i) z i.succ:=by
    have h:=((smooth i).hasFDerivAt.comp b up.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℝ (F i∘c30rHeightPoint w) b (endUnitAxis i)=_
    rw [h]
    change fderiv ℝ (F i) z (fderiv ℝ (c30rHeightPoint w) b (endUnitAxis i))=fderiv ℝ (F i) z (eAxis i.succ)
    rw [c30rTrueTangentColumnOfHeight w b wd i,c30rGraphTangentColumn,map_add,map_smul,nil,smul_zero,add_zero]
  refine ⟨?_,?_⟩
  · intro i
    change DifferentiableAt ℝ ((F i) ∘ c30rHeightPoint w) b
    exact (smooth i).comp b up.differentiableAt
  have curv:=stationaryGraphMeanCurvature_reads_actual_spatialDiv G f z gd (c30rSourceMetricSym D p z) neg ins
    (differentiableAt_pi.mp fd) hp st
  rw [curv]
  simp only [p₁];rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_unchanged_original_metric_reads_its_own_stationary_R11_spatial_flux_as_the_genuine_normal_divergence
