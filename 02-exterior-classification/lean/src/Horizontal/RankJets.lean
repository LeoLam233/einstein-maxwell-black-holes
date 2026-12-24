import C30RSeatHorizontalRankFlux
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


theorem c30rActiveDJet (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (z:SpaceTimeModel) (hz:c30rInsideSource H p z):
    DifferentiableAt ℝ (c30rOriginalActiveD D Q p s) z := by
  let v:=c30rOldData D Q p
  have dm:DifferentiableAt ℝ (fun d:C30ROldData=>c30rDataRealD (s,d)) (v z):=by unfold c30rDataRealD;fun_prop
  have real:DifferentiableAt ℝ ((fun d:C30ROldData=>c30rDataRealD (s,d))∘v) z:=dm.comp z (c30rOldDataDifferentiable D Q p z hz)
  apply real.congr_of_eventuallyEq
  filter_upwards [(c30rInsideSourceOpen H p).mem_nhds hz] with x hx
  exact (c30rDataRealDEqualsOriginal D Q p s x hx).symm

theorem c30rActiveDFlow (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (z:SpaceTimeModel) (hz:c30rInsideSource H p z) (t:ℝ):
    c30rOriginalActiveD D Q p s (z+t • eAxis 0)=c30rOriginalActiveD D Q p s z := by
  let r:=c30rSourceRoom D p
  have x:c30rInsideSource H p (z+t • eAxis 0):=by unfold c30rInsideSource;rw [actual_axisRepack_translate];exact hz
  have i:r z∈H.outside:=(D.product (_, _)).property
  have eq:c30rOldData D Q p (z+t • eAxis 0)=c30rOldData D Q p z:=by
    unfold c30rOldData
    rw [c30rSourceMetricFlow D p z hz t,c30rSourceRoomFlow D p z t,Q.aFlow _ i t,Q.bFlow _ i t,Q.twistFlow _ i t]
  exact ((c30rDataRealDEqualsOriginal D Q p s _ x).symm.trans ((congrArg (fun k=>c30rDataRealD (s,k)) eq).trans (c30rDataRealDEqualsOriginal D Q p s z hz)))

theorem c30rGaugeRankJetAt (g:Cov2) (v:SpaceTimeModel→V4) (d:SpaceTimeModel→ℝ) (z:SpaceTimeModel)
    (gd:MetricJetAt g z) (vd:∀i,DifferentiableAt ℝ (fun y=>v y i) z) (dd:DifferentiableAt ℝ d z) (nz:d z≠0):
    MetricJetAt (fun y=>actualRankMetric (g y) stationTime (v y) (d y)) z := by
  let B:=fun y=>actualRankA stationTime (v y) (d y)
  have ds (i j:Ix4):DifferentiableAt ℝ (fun y=>B y i j) z:=by
    simp only [B,actualRankA,rankTerm_slot,Matrix.add_apply]
    exact (differentiableAt_const ((1:R4) i j)).add ((c30rScalarQuotientJet (vd j) dd nz).const_mul (stationTime i))
  have dg(i j:Ix4):DifferentiableAt ℝ (fun y=>((B y).transpose*g y) i j) z:=by
    simp_rw [Matrix.mul_apply,Matrix.transpose_apply];apply DifferentiableAt.fun_sum;intro k hk
    exact (ds k i).mul (gd k j)
  intro i j
  change DifferentiableAt ℝ (fun y=>d y*(((B y).transpose*g y)*B y) i j) z
  apply dd.mul
  simp_rw [Matrix.mul_apply];apply DifferentiableAt.fun_sum;intro k hk
  exact (dg i k).mul (ds k j)

theorem c30rGaugeRankSym (g:R4) (b:V4) (d:ℝ) (sym:g.transpose=g):
    (actualRankMetric g stationTime b d).transpose=actualRankMetric g stationTime b d := by
  simp only [actualRankMetric,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose,sym,Matrix.mul_assoc]

theorem c30rSharpLiftComponentsDifferentiable (g:Cov2) (G:Cov2) (f:GraphSlopeField) (L:SpaceTimeModel→ℝ) (v:SpaceTimeModel→V4)
    (s:ℝ) (z:SpaceTimeModel) (gd:MetricJetAt g z) (iv:MetricJetAt (fun y=>(G y)⁻¹) z)
    (fd:∀i,DifferentiableAt ℝ (fun y=>f y i) z) (hp:0<stationaryGraphPressure G f z)
    (ld:DifferentiableAt ℝ L z) (lp:0<L z) (vd:∀i,DifferentiableAt ℝ (fun y=>v y i) z) (i:Ix4):
    DifferentiableAt ℝ (fun y=>c30rNativeGaugeLift g y (c30rSourceLambda s) (L y) (v y)
      (L y^(-(1/3):ℝ) • stationaryGraphNormalCoord G f y) i) z := by
  let V:=fun y=>L y^(-(1/3):ℝ) • stationaryGraphNormalCoord G f y
  have la:DifferentiableAt ℝ (fun y=>L y^(-(1/3):ℝ)) z:=ld.rpow_const (Or.inl lp.ne')
  have dV (k:Ix4):DifferentiableAt ℝ (fun y=>V y k) z:=la.mul (stationaryGraphNormalCoord_differentiable G f z iv fd hp k)
  have ds:DifferentiableAt ℝ (fun y=>chartB g y (eAxis 0) (V y)) z:=by
    simp_rw [chartB_eval]
    apply DifferentiableAt.fun_sum;intro a ha
    apply DifferentiableAt.fun_sum;intro j hj
    exact (gd a j).mul ((dV j).const_mul (eAxis 0 a))
  have vread (y:SpaceTimeModel):c30rGaugeOne (v y) (V y)=∑j,v y j*V y j:=by
    simp only [c30rGaugeOne,_root_.sum_apply,_root_.smul_apply,smul_eq_mul];rfl
  have vst:DifferentiableAt ℝ (fun y=>c30rGaugeOne (v y) (V y)) z:=by
    simp_rw [vread]
    apply DifferentiableAt.fun_sum;intro j hj;exact (vd j).mul (dV j)
  change DifferentiableAt ℝ (fun y=>V y i+((-c30rSourceLambda s*L y)*chartB g y (eAxis 0) (V y)-c30rGaugeOne (v y) (V y))*eAxis 0 i) z
  exact (dV i).add (((((ld.const_mul (-c30rSourceLambda s)).mul ds).sub vst)).mul_const _)

#print axioms c30rSharpLiftComponentsDifferentiable
end
end EMClassification.Tod4
