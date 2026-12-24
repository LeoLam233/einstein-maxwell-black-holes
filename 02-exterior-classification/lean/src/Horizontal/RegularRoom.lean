import C30RSeatHorizontalStationaryFlux
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

theorem c30rTrueSharpGraphPressureContinuousAt (G:Cov2) (f:GraphSlopeField) (z:SpaceTimeModel)
    (gd:MetricJetAt G z) (fd:DifferentiableAt ℝ f z) (hp:0<stationaryGraphPressure G f z) :
    ContinuousAt (stationaryGraphPressure G f) z := by
  have inv:MetricJetAt (fun y=>(G y)⁻¹) z:=nullArea_chartMetric_inverse_differentiableAt G gd (c30rPressure_forces_metric_nonsingular G f z hp).ne_zero
  have F (i:Ix3):ContinuousAt (fun y=>f y i) z:=(differentiableAt_pi.mp fd i).continuousAt
  have Q (i j:Ix4):ContinuousAt (fun y=>(G y)⁻¹ i j) z:=(inv i j).continuousAt
  have A:ContinuousAt (fun y=>∑ i:Ix3,(G y)⁻¹ 0 i.succ*f y i) z:=by
    simp only [Fin.sum_univ_three]; fun_prop (disch := first | exact Q _ _ | exact F _)
  have B:ContinuousAt (fun y=>∑ i:Ix3,∑ j:Ix3,(G y)⁻¹ i.succ j.succ*f y i*f y j) z:=
    by
      simp only [Fin.sum_univ_three]; fun_prop (disch := first | exact Q _ _ | exact F _)
  exact ((continuousAt_const.sub (Q 0 0)).add (continuousAt_const.mul A)).sub B

/-- A strict spacelike graph chamber really persists around the
point of evaluation. No independently supplied coordinate ball, lapse
floor or neighborhood inequality is used to differentiate its flux. -/
theorem c30rTrueHorizontalGraphChamberAt
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) :
    ∀ᶠ x in 𝓝 b,DifferentiableAt ℝ w x ∧ c30rInsideSource H p (c30rHeightPoint w x) ∧
      c30rOriginalF H (c30rLocalGraphInSpacetime D p w x)<1 ∧
      0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w x) := by
  let r:=c30rHeightPoint w
  let z:=r b
  let G:=c30rGSharpFromOriginal D Q p s
  let g:=c30rSourceMetric D p
  let f:=c30rHeightSlope w
  have first:=wd.differentiableAt (by norm_num)
  have neigh:∀ᶠ x in 𝓝 b,DifferentiableAt ℝ w x:=(wd.eventually (by norm_num)).mono (fun x c=>c.differentiableAt (by norm_num))
  have dR:HasFDerivAt r _ b:=actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp b (first.hasFDerivAt.prodMk (hasFDerivAt_id b))
  have valid:∀ᶠ x in 𝓝 z,c30rInsideSource H p x:=(c30rInsideSourceOpen H p).mem_nhds hz
  have dd:DifferentiableAt ℝ (fderiv ℝ w) b:=(wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have xc:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have fd:DifferentiableAt ℝ f z:=(c30rPhysicalHeightHessianJet w z (xc.symm ▸ dd)).1
  have dg:DifferentiableAt ℝ G z:=(c30rRealParameterFderivFormula D Q p z hz hf s hs).1
  have GD:MetricJetAt G z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp dg i) j
  have co:=c30rTrueSharpGraphPressureContinuousAt G f z GD fd hp
  have pp:∀ᶠ x in 𝓝 z,0<stationaryGraphPressure G f x:=co.eventually (Ioi_mem_nhds hp)
  have old:DifferentiableAt ℝ g z:=(c30rOldDataDifferentiable D Q p z hz).fst
  have norm (x:SpaceTimeModel) (hx:c30rInsideSource H p x):c30rOriginalF H (c30rSourceRoom D p x)= -g x 0 0:=by
    have e:=(c30rSourceMetricClock D p x hx).symm
    exact e.trans (by simp [sharpNorm,stationTime,Matrix.mulVec,dotProduct,ite_mul,mul_ite,g])
  have oldc:ContinuousAt (fun x=> -g x 0 0) z:=(differentiableAt_pi.mp (differentiableAt_pi.mp old 0) 0).continuousAt.neg
  have gap:∀ᶠ x in 𝓝 z,-g x 0 0<1:=oldc.eventually (Iio_mem_nhds ((norm z hz).symm.trans_lt hf))
  filter_upwards [neigh,dR.continuousAt.eventually valid,dR.continuousAt.eventually gap,dR.continuousAt.eventually pp] with x h i g₀ hP
  exact ⟨h,i,(norm (r x) i).trans_lt g₀,hP⟩

#print axioms c30rTrueHorizontalGraphChamberAt
end
end EMClassification.Tod4

