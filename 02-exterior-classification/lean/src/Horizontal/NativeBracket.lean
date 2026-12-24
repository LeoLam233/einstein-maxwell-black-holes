import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalRankFrame
import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



def c30rTrueLiftVerticalCoefficient (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (i:Ix3) (z:SpaceTimeModel):ℝ:=
  let U:=c30rGraphTangentColumn (c30rHeightSlope w z) i
  c30rHeightSlope w z i+((-c30rSourceLambda s*c30rSourceL D Q p s z)*chartB (c30rSourceMetric D p) z (eAxis 0) U-c30rGaugeOne (v z) U)

theorem c30rHorizontalBasisHasTheTrueVerticalCoefficient (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (z:SpaceTimeModel) (i:Ix3):
    c30rNativeHorizontalGraphColumn D Q p s v w z i=eAxis i.succ+c30rTrueLiftVerticalCoefficient D Q p s v w i z • eAxis 0 := by
  change (eAxis i.succ+_ • eAxis 0)+_ • eAxis 0=eAxis i.succ+(_+_) • eAxis 0
  rw [add_smul,add_assoc]

theorem c30rTrueVerticalCoefficientJets (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z)) (v:SpaceTimeModel→V4)
    (vd:∀i,DifferentiableAt ℝ (fun x=>v x i) z) (vt:∀ᶠ t:ℝ in 𝓝 0,v (normChartLine z (eAxis 0) t)=v z) (i:Ix3):
    let C:=c30rTrueLiftVerticalCoefficient D Q p s v w i
    DifferentiableAt ℝ C z ∧ fderiv ℝ C z (eAxis 0)=0 := by
  intro C
  let g:=c30rSourceMetric D p
  let L:=c30rSourceL D Q p s
  let f:=c30rHeightSlope w
  let U:=fun x=>c30rGraphTangentColumn (f x) i
  have ld:DifferentiableAt ℝ L z:=c30rGlobalLInTrueRoomDifferentiable D Q p s hs z hz hf
  have gd:DifferentiableAt ℝ g z:=(c30rOldDataDifferentiable D Q p z hz).fst
  have dF:=differentiableAt_pi.mp (c30rPhysicalHeightHessianJet w z dd).1
  have dU (k:Ix4):DifferentiableAt ℝ (fun y=>U y k) z:=
    (differentiableAt_const (eAxis i.succ k)).add ((dF i).mul_const (eAxis 0 k))
  have dG:DifferentiableAt ℝ (fun y=>chartB g y (eAxis 0) (U y)) z:=by
    simp_rw [chartB_eval]
    apply DifferentiableAt.fun_sum;intro a ha;apply DifferentiableAt.fun_sum;intro j hj
    exact (differentiableAt_pi.mp (differentiableAt_pi.mp gd a) j).mul ((dU j).const_mul _)
  have dV:DifferentiableAt ℝ (fun y=>c30rGaugeOne (v y) (U y)) z:=by
    simp only [c30rGaugeOne,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    apply DifferentiableAt.fun_sum;intro j hj;exact (vd j).mul (dU j)
  have dC:DifferentiableAt ℝ C z:=(dF i).add ((((ld.const_mul (-c30rSourceLambda s)).mul dG).sub dV))
  have fixed:C∘normChartLine z (eAxis 0)=ᶠ[𝓝 (0:ℝ)]fun _=>C z:=by
    filter_upwards [vt] with t ve
    change c30rTrueLiftVerticalCoefficient D Q p s v w i (z+t • eAxis 0)=_
    simp only [C,c30rTrueLiftVerticalCoefficient,chartB_eval,c30rHeightSlopeIsStationary w z t,(c30rTrueSourceScalarFlow D Q p z hz t s).1,c30rSourceMetricFlow D p z hz t]
    change _=_
    rw [show v (z+t • eAxis 0)=v z from ve]
  exact ⟨dC,(norm_chart_line_differentiates C (eAxis 0) dC).unique ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq fixed)⟩

/-- Native, full four-dimensional field bracket of the actually lifted
graph basis, including the original nontrivial time coefficient.
Stationarity, NOT commutativity of the horizontal lifts, removes the
time derivatives. The result is the curl written along the graph. -/
theorem c30rGenuineHorizontalLiftBracketIsTheTrueGraphCurl (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (v:SpaceTimeModel→V4) (vd:∀i,DifferentiableAt ℝ (fun x=>v x i) (c30rHeightPoint w b))
    (vt:∀ᶠ t:ℝ in 𝓝 0,v (normChartLine (c30rHeightPoint w b) (eAxis 0) t)=v (c30rHeightPoint w b)) (i j:Ix3):
    let z:=c30rHeightPoint w b
    let E:=fun k x=>c30rNativeHorizontalGraphColumn D Q p s v w x k
    let C:=c30rTrueLiftVerticalCoefficient D Q p s v w
    chartTrueFieldBracket (E i) (E j) z=
      (fderiv ℝ (C j∘c30rHeightPoint w) b (endUnitAxis i)-fderiv ℝ (C i∘c30rHeightPoint w) b (endUnitAxis j)) • eAxis 0 := by
  intro z E C
  let I:=c30rHeightPoint w
  let T:=eAxis 0
  have spa:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z):=spa.symm ▸ (wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have dr (k:Ix3):DifferentiableAt ℝ (C k) z ∧ fderiv ℝ (C k) z T=0:=c30rTrueVerticalCoefficientJets D Q p s hs w z hz hf dd v vd vt k
  have he (k:Ix3):E k=(fun x=>eAxis k.succ+C k x • T):=funext (fun x=>c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w x k)
  have eJ (k:Ix3) (V:SpaceTimeModel):fderiv ℝ (E k) z V=(fderiv ℝ (C k) z V) • T:=by
    rw [he]
    have jt:=(((dr k).1.hasFDerivAt.smul_const T).const_add (eAxis k.succ)).fderiv
    rw [jt];rfl
  have dI:DifferentiableAt ℝ I b:=(actualAxisRepack.symm.contDiff.contDiffAt.comp b (wd.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have chain (i j:Ix3):fderiv ℝ (C j∘I) b (endUnitAxis i)=fderiv ℝ (C j) z (E i z):=by
    rw [((dr j).1.hasFDerivAt.comp b dI.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,he]
    rw [c30rTrueTangentColumnOfHeight w b (wd.differentiableAt (by norm_num))]
    change fderiv ℝ (C j) z (eAxis i.succ+_ • T)=fderiv ℝ (C j) z (eAxis i.succ+_ • T)
    simp only [map_add,map_smul,smul_eq_mul,(dr j).2,mul_zero]
  change fderiv ℝ (E j) z (E i z)-fderiv ℝ (E i) z (E j z)=(_-_) • T
  rw [eJ,eJ,sub_smul,chain,chain]

#print axioms c30rGenuineHorizontalLiftBracketIsTheTrueGraphCurl
end
end EMClassification.Tod4
