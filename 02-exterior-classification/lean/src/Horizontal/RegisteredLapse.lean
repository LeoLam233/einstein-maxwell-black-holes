import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalRankFrame
import C30RSeatHorizontalAmbientShape
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rNativeLiftOfKillingClock (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (norm:v z 0=1-c30rOriginalActiveD D Q p s z):
    let L:=c30rSourceL D Q p s z
    c30rNativeGaugeLift (c30rSourceMetric D p) z (c30rSourceLambda s) L (v z) (eAxis 0)=L • eAxis 0 := by
  intro L
  let y:=c30rSourceRoom D p z;let d:=c30rOriginalActiveD D Q p s z
  let g:=c30rSourceMetric D p
  let f:=c30rOriginalF H y;let l:=c30rSourceLambda s;let q:=sharpQ l f
  have a:=c30rLambda_price s hs
  have q0:q≠0:=((sharp_parameters_positive l f a.1 a.2 hf).1).ne'
  have clock:chartB g z (eAxis 0) (eAxis 0) = -f:=by
    have eq:=c30rNativeTensorFromActualChartRows H.g g (c30rSourceRoom D p) z (fun _ _=>rfl) (eAxis 0) (eAxis 0)
    rw [c30rSourceClockIsOriginal D p z hz] at eq;simpa only [f,c30rOriginalF,neg_neg] using eq
  have lq:L*q=d:=by change d/q*q=d;rw [div_mul_cancel₀ _ q0]
  have coef:1+((-l*L)*(-f)-(1-d))=L:=by
    change L*(1-l*f)=d at lq;linarith only [lq]
  change eAxis 0+((-l*L)*chartB g z (eAxis 0) (eAxis 0)-c30rGaugeOne (v z) (eAxis 0)) • eAxis 0=_
  rw [clock,c30rGaugeOne_axis,norm]
  calc
    _=(1+((-l*L)*(-f)-(1-d))) • eAxis 0:=by rw [add_smul,one_smul]
    _=_:=by rw [coef]

theorem c30rMeasuredNativeRankLapse (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (f:GraphSlopeField) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (norm:v z 0=1-c30rOriginalActiveD D Q p s z) (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) f z):
    let L:=c30rSourceL D Q p s z
    let G:=c30rGSharpFromOriginal D Q p s
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v f z
    (-(chartB A z n (Real.sqrt (1-s^2) • eAxis 0)))=c30rScaledPhysicalLapse s L (stationaryGraphPressure G f z) := by
  intro L G A n
  let ν:=stationaryGraphNormalCoord G f z
  let t:=L^(-(1/3):ℝ);let k:=L^(-(2/3):ℝ);let a:=Real.sqrt (1-s^2)
  have lp:0<L:=c30rTrueGlobalLPositive Q s hs _ hf
  have k0:k≠0:=(Real.rpow_pos_of_pos lp _).ne'
  have factor:t=L*k*k:=by
    change L^(-(1/3):ℝ)=L*L^(-(2/3):ℝ)*L^(-(2/3):ℝ)
    conv_rhs => lhs;lhs;rw [←Real.rpow_one L]
    rw [←Real.rpow_add lp,←Real.rpow_add lp];norm_num
  have clk:=c30rNativeLiftOfKillingClock D Q p s hs v z hz hf norm
  have ee:=c30rTrueNativeLiftToSharpBilinear D Q p s hs v z hz hf norm (t • ν) (eAxis 0)
  let E:=c30rNativeGaugeLift (c30rSourceMetric D p) z (c30rSourceLambda s) L (v z)
  change E (eAxis 0)=L • eAxis 0 at clk
  change k*chartB A z n (E (eAxis 0))=chartB G z (t • ν) (eAxis 0) at ee
  rw [clk] at ee
  simp only [map_smul,_root_.smul_apply,smul_eq_mul] at ee
  have row:chartB A z n (eAxis 0)=k*chartB G z ν (eAxis 0):=by
    apply mul_left_cancel₀ (a:=k*L) (mul_ne_zero k0 lp.ne')
    rw [factor] at ee
    linear_combination ee
  rw [c30rScaledPhysicalLapse_is_pairing G f z (c30rPhysicalSharp_symmetric D Q p s z) (c30rPressure_forces_metric_nonsingular G f z hp) s L lp,map_smul,smul_eq_mul,row]
  ring

theorem c30rActualRankNormalPerpendicularAtEveryHeight (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (norm:v z 0=1-c30rOriginalActiveD D Q p s z) (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) z) (i:Ix3):
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let E:=c30rNativeHorizontalGraphColumn D Q p s v w z
    chartB A z (n z) (E i)=0 := by
  intro A n E
  let G:=c30rGSharpFromOriginal D Q p s
  let f:=c30rHeightSlope w
  let α:=actualFillingTimeGraphConormal (f z)
  let ν:=stationaryGraphNormalCoord G f z
  let U:=c30rGraphTangentColumn (f z) i
  let L:=c30rSourceL D Q p s z
  let t:=L^(-(1/3):ℝ)
  let k:=L^(-(2/3):ℝ)
  have k0:k≠0:=(Real.rpow_pos_of_pos (c30rTrueGlobalLPositive Q s hs _ hf) _).ne'
  have zero:α ⬝ᵥ (fun j=>U j)=0:=by
    have Z (j:Ix3):U j.succ=(if j=i then 1 else 0):=by change (if j.succ=i.succ then (1:ℝ) else 0)+f z i*(if j.succ=0 then 1 else 0)=_;simp
    have t0:U 0=f z i:=by change (if (0:Ix4)=i.succ then (1:ℝ) else 0)+f z i*(if (0:Ix4)=0 then 1 else 0)=_;simp [Ne.symm (Fin.succ_ne_zero i)]
    rw [dotProduct,Fin.sum_univ_succ];simp [α,actualFillingTimeGraphConormal,Z,t0,mul_ite]
  have old:=c30rEveryTangentReadsRaisedNormal G f z (c30rPhysicalSharp_symmetric D Q p s z) hp
  have Gperp:chartB G z ν U=0:=(old.2 U).trans (by rw [zero,mul_zero])
  have law:=c30rTrueNativeLiftToSharpBilinear D Q p s hs v z hz hf norm (t • ν) U
  change k*chartB A z (n z) (E i)=chartB G z (t • ν) U at law
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,Gperp,mul_zero] at law
  exact (mul_eq_zero.mp law).resolve_left k0

#print axioms c30rMeasuredNativeRankLapse
#print axioms c30rActualRankNormalPerpendicularAtEveryHeight
end
end EMClassification.Tod4

