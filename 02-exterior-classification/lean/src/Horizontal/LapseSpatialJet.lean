import C30RSeatHorizontalTrueKillingLapse
import C30RSeatHorizontalMeasuredCurvature
import C30RSeatHorizontalPhysicalShapeTrace
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- A derivative along the transformed true horizontal lift is the
ordinary spatial derivative of the original measured lapse function on
THIS height. The missing vertical term is zero by the same clock. -/
theorem c30rMeasuredLapseJetOnEachActualHorizontalColumn
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))
    (v:SpaceTimeModel→V4) (norm:∀ᶠ x in 𝓝 (c30rHeightPoint w b),v x 0=1-c30rOriginalActiveD D Q p s x)
    (vd:∀i,DifferentiableAt ℝ (fun x=>v x i) (c30rHeightPoint w b))
    (vt:∀ᶠ t:ℝ in 𝓝 0,v (normChartLine (c30rHeightPoint w b) (eAxis 0) t)=v (c30rHeightPoint w b)) (i:Ix3):
    let z:=c30rHeightPoint w b
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let e:=c30rNativeHorizontalGraphColumn D Q p s v w z i
    let Y:=Real.sqrt (1-s^2) • eAxis 0
    let L:=fun x=> -chartB A x (n x) Y
    fderiv ℝ L z e=fderiv ℝ (c30rOriginalMeasuredGraphLapse D Q p s w) b (endUnitAxis i) := by
  intro z A n e Y L
  let G:=c30rGSharpFromOriginal D Q p s
  let f:=c30rHeightSlope w
  let a:=Real.sqrt (1-s^2)
  let ι:=c30rHeightPoint w
  have a0:0<a:=Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have sc:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.le⟩
  have dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z):=(show c30rSpatialProjection z=b from c30rHeightPoint_spatial w b).symm ▸ (wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨jet,_,_,nd,_⟩:=c30rActualRankFieldAndNormalJets D Q p s sc w z hz hf dd hp v norm vd
  have ld:DifferentiableAt ℝ L z:=by
    change DifferentiableAt ℝ (fun y=> -chartB A y (n y) Y) z;apply DifferentiableAt.neg;simp_rw [chartB_eval]
    exact DifferentiableAt.fun_sum (fun r _=>DifferentiableAt.fun_sum (fun k _=>(jet r k).mul (((axisRead r).differentiableAt.comp z nd).mul_const (Y k))))
  have time:=c30rTrueFieldsStationaryAlongTheMeasuredClock D Q p s v w z hz vt
  have frozen:L∘normChartLine z Y=ᶠ[𝓝 (0:ℝ)]fun _=>L z:=by
    filter_upwards [time] with t x
    change -chartB A (normChartLine z Y t) (n (normChartLine z Y t)) Y= -chartB A z (n z) Y
    change A (normChartLine z Y t)=A z ∧ n (normChartLine z Y t)=n z at x
    simp_rw [chartB_eval];rw [x.1,x.2]
  have y0: fderiv ℝ L z Y=0:=(norm_chart_line_differentiates L Y ld).unique ((hasDerivAt_const (0:ℝ) (L z)).congr_of_eventuallyEq frozen)
  have t0:fderiv ℝ L z (eAxis 0)=0:=by
    change fderiv ℝ L z (a • eAxis 0)=0 at y0;rw [map_smul,smul_eq_mul] at y0;exact (mul_eq_zero.mp y0).resolve_left a0.ne'
  have gd:DifferentiableAt ℝ G z:=(c30rRealParameterFderivFormula D Q p z hz hf s sc).1
  have ip:MetricJetAt G z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp gd i) j
  have fd:DifferentiableAt ℝ f z:=(c30rPhysicalHeightHessianJet w z dd).1
  have pr:∀ᶠ y in 𝓝 z,0<stationaryGraphPressure G f y:=(c30rTrueSharpGraphPressureContinuousAt G f z ip fd hp).eventually (Ioi_mem_nhds hp)
  have eq:∀ᶠ y in 𝓝 z,L y=c30rScaledPhysicalLapse s (c30rSourceL D Q p s y) (stationaryGraphPressure G f y):=by
    filter_upwards [c30rWholeOriginalChamberNear D Q p z hz hf,pr,norm] with y h q ok
    exact c30rMeasuredNativeRankLapse D Q p s sc v f y h.1 h.2 ok q
  have w1:=wd.differentiableAt (by norm_num)
  have ji:DifferentiableAt ℝ ι b:=actualAxisRepack.symm.toContinuousLinearMap.differentiableAt.comp b (w1.prodMk differentiableAt_id)
  have jf:L∘ι=ᶠ[𝓝 b]c30rOriginalMeasuredGraphLapse D Q p s w:=ji.continuousAt.tendsto.eventually eq
  have target:=congrArg (fun h:SpaceModel→L[ℝ]ℝ=>h (endUnitAxis i)) jf.fderiv_eq
  rw [fderiv_comp b ld ji] at target
  have col:=c30rTrueTangentColumnOfHeight w b w1 i
  change fderiv ℝ L z (fderiv ℝ ι b (endUnitAxis i))=_ at target
  change fderiv ℝ ι b (endUnitAxis i)=c30rGraphTangentColumn (f z) i at col
  rw [col] at target
  change fderiv ℝ L z (c30rGraphTangentColumn (f z) i+_ • eAxis 0)=_
  rw [map_add,map_smul,smul_eq_mul,t0,mul_zero,add_zero];exact target

#print axioms c30rMeasuredLapseJetOnEachActualHorizontalColumn
end
end EMClassification.Tod4

