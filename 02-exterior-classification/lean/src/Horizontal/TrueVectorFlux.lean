import C30RSeatHorizontalMeasuredCurvature
import C30RSeatHorizontalKillingDensity
import C30RSeatHorizontalVectorDensity
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- On the actual tilted spatial graph the divergence of any genuine
stationary spacetime vector is the intrinsic divergence of the TRUE
lapse times its own spatial components. No choice of normal, base
density, divergence equality or coefficient derivatives is required. -/
theorem c30rTrueStationaryGraphFluxAgreesWithItsIntrinsicLeviCivitaDivergence
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (norm:∀ᶠ x in 𝓝 (c30rHeightPoint w b),v x 0=1-c30rOriginalActiveD D Q p s x)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))
    (vj:∀i,DifferentiableAt ℝ (fun y=>v y i) (c30rHeightPoint w b)) (V:SpaceTimeModel→SpaceTimeModel) (vd:DifferentiableAt ℝ V (c30rHeightPoint w b))
    (st:∀ᶠ t:ℝ in 𝓝 0,c30rSourceRankField D Q p s v (normChartLine (c30rHeightPoint w b) (eAxis 0) t)=c30rSourceRankField D Q p s v (c30rHeightPoint w b) ∧
      V (normChartLine (c30rHeightPoint w b) (eAxis 0) t)=V (c30rHeightPoint w b)):
    let z:=c30rHeightPoint w b
    let A:=c30rSourceRankField D Q p s v
    let h:=c30rTrueInducedHorizontalGram D Q p s w
    let N:=c30rOriginalMeasuredGraphLapse D Q p s w
    let Z:SpaceModel→Ix3→ℝ:=fun y i=>N y*V (c30rHeightPoint w y) i.succ
    actualHorizontalIntrinsicDivergence h Z b=N b*chartVectorDivergence A V z := by
  intro z A h N Z
  let I:=c30rHeightPoint w
  let ρ:=actualHorizontalChartDensity h
  let a:=Real.sqrt (1-s^2)
  let F:=fun (i:Ix3) x=>chartVolumeDensity A (I x)*V (I x) i.succ
  have wc:=wd.differentiableAt (by norm_num)
  have dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z):=(show c30rSpatialProjection z=b from c30rHeightPoint_spatial w b).symm ▸ (wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨jet,nd,sym,_,_⟩:=c30rActualRankFieldAndNormalJets D Q p s hs w z hz hf dd hp v norm vj
  obtain ⟨fd,full⟩:=c30rRealStationaryVectorDivergenceOnTheGivenGraph A V w b wc jet (sym z) nd vd st
  change ∀i,DifferentiableAt ℝ (F i) b at fd
  change chartVolumeDensity A z*chartVectorDivergence A V z=∑i,fderiv ℝ (F i) b (endUnitAxis i) at full
  have di:DifferentiableAt ℝ I b:=actualAxisRepack.symm.toContinuousLinearMap.differentiableAt.comp b (wc.prodMk differentiableAt_id)
  have chamber:=c30rTrueHorizontalGraphChamberAt D Q p s hs w b wd hz hf hp
  have vol:∀ᶠ x in 𝓝 b,0<ρ x ∧ ρ x*N x=a*chartVolumeDensity A (I x):=by
    filter_upwards [chamber,di.continuousAt.eventually norm] with x hx q
    exact c30rMeasuredHorizontalLapseVolumeIsTheNativeStationaryDensity D Q p s hs v w x hx.1 hx.2.1 hx.2.2.1 q hx.2.2.2
  have eq(i:Ix3):(fun x=>ρ x*Z x i)=ᶠ[𝓝 b](fun x=>a*F i x):=by
    filter_upwards [vol] with x h;change ρ x*(N x*V (I x) i.succ)=a*(chartVolumeDensity A (I x)*V (I x) i.succ);rw [←mul_assoc,h.2];ring
  have det:0<(h b).det:=Real.sqrt_pos.mp vol.self_of_nhds.1
  have hD:=c30rTrueHorizontalGramDifferentiable D Q p s hs w b wd hz hf hp
  have rd:DifferentiableAt ℝ ρ b:=(actualHorizontal_density_chart_partial h b 0 det hD).1
  have zd(i:Ix3):DifferentiableAt ℝ (fun x=>Z x i) b:=by
    apply ((c30rScalarQuotientJet ((fd i).const_mul a) rd vol.self_of_nhds.1.ne')).congr_of_eventuallyEq
    filter_upwards [eq i,vol] with x ex vx;apply (eq_div_iff vx.1.ne').mpr;rw [mul_comm];exact ex
  have yd(i:Ix3):fderiv ℝ (fun x=>ρ x*Z x i) b (horizontalSpatialAxis i)=a*fderiv ℝ (F i) b (endUnitAxis i):=by
    rw [actualHorizontal_axes_same_as_intrinsic,(eq i).fderiv_eq,((fd i).hasFDerivAt.const_mul a).fderiv];rfl
  have sp:=actualHorizontal_density_divergence_true h Z b det hD (Eventually.of_forall (c30rTrueHorizontalGramSymmetric D Q p s w)) zd
  change (∑i,fderiv ℝ (fun x=>ρ x*Z x i) b (horizontalSpatialAxis i))=ρ b*actualHorizontalIntrinsicDivergence h Z b at sp
  simp only [yd,←Finset.mul_sum,←full] at sp
  apply (mul_left_cancel₀ (a:=ρ b) vol.self_of_nhds.1.ne')
  rw [←sp,←mul_assoc,←vol.self_of_nhds.2,mul_assoc]

#print axioms c30rTrueStationaryGraphFluxAgreesWithItsIntrinsicLeviCivitaDivergence
end
end EMClassification.Tod4

