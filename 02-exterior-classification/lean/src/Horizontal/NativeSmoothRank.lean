import C30RSeatHorizontalNativeSmoothData
import C30RSeatHorizontalMeasuredCurvature
import C30RSeatHorizontalGraphGaugeJets
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rGraphGaugeIsSmoothInTheSameRegister {q:H.outside} (W:ActualAffinePhysicalBox H q) (Q:ActualNormalizedErnstPotentials H)
    (s:ℝ) (l:SpaceTimeModel→V4) (good:W.c30rPrimitive Q s l) (F:SpaceTimeModel→SpaceTimeModel)
    (z:SpaceTimeModel) (fs:ContDiffAt ℝ ∞ F z) (ins:F z∈W.dom) (i:Ix4):
    ContDiffAt ℝ ∞ (fun x=>c30rReadOne F l x i) z := by
  have dd:ContDiffAt ℝ ∞ (fderiv ℝ F) z:=fs.fderiv_right (by simp)
  have A(k:Ix4):ContDiffAt ℝ ∞ (fun x=>axisRead k (fderiv ℝ F x (eAxis i))) z:=
    (axisRead k).contDiff.contDiffAt.comp z (dd.clm_apply contDiffAt_const)
  change ContDiffAt ℝ ∞ (fun x=>c30rGaugeOne (l (F x)) (fderiv ℝ F x (eAxis i))) z
  simp only [c30rGaugeOne,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  exact ContDiffAt.sum (fun j _=>(((good.1 j).contDiffAt (W.dom_open.mem_nhds ins)).comp z fs).mul (A j))

set_option maxHeartbeats 0 in
theorem c30rTrueSmoothRankAndNormal (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (z:SpaceTimeModel)
    (wz:ContDiffAt ℝ ∞ w (c30rSpatialProjection z)) (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) z)
    (v:SpaceTimeModel→V4) (vs:∀i,ContDiffAt ℝ ∞ (fun x=>v x i) z):
    ContDiffAt ℝ ∞ (c30rSourceRankField D Q p s v) z ∧ ContDiffAt ℝ ∞ (c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)) z := by
  let d:=c30rOriginalActiveD D Q p s
  let L:=c30rSourceL D Q p s
  let g:=c30rSourceMetric D p
  let G:=c30rGSharpFromOriginal D Q p s
  let f:=c30rHeightSlope w
  let V:=fun x=>L x^(-(1/3):ℝ) • stationaryGraphNormalCoord G f x
  have gs:ContDiffAt ℝ ∞ g z:=(c30rGenuineOriginalSourceDataSmooth D Q p z hz).fst
  have gj(i j:Ix4):ContDiffAt ℝ ∞ (fun x=>g x i j) z:=contDiffAt_pi.mp (contDiffAt_pi.mp gs i) j
  obtain ⟨sharp,ds,ls⟩:=c30rGenuineSharpMetricAndPricesSmooth D Q p s hs z hz hf
  have d0:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 _ (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
  have nz:d z≠0:=((sq_pos_of_pos d0.1).trans_le d0.2.2.1).ne'
  have lp:0<L z:=c30rTrueGlobalLPositive Q s hs _ hf
  let B:=fun x=>actualRankA stationTime (v x) (d x)
  have b(i j:Ix4):ContDiffAt ℝ ∞ (fun x=>B x i j) z:=by
    simp only [B,actualRankA,rankTerm_slot,Matrix.add_apply]
    exact contDiffAt_const.add (contDiffAt_const.mul ((vs j).div ds nz))
  have bg(i j:Ix4):ContDiffAt ℝ ∞ (fun x=>((B x).transpose*g x) i j) z:=by
    simp_rw [Matrix.mul_apply,Matrix.transpose_apply];exact ContDiffAt.sum (fun k _=>(b k i).mul (gj k j))
  refine ⟨contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (fun j=>?_)),?_⟩
  · change ContDiffAt ℝ ∞ (fun x=>d x*(((B x).transpose*g x)*B x) i j) z
    apply ds.mul;simp_rw [Matrix.mul_apply];exact ContDiffAt.sum (fun k _=>(bg i k).mul (b k j))
  · have fs:ContDiffAt ℝ ∞ f z:=c30rReadSpatialDerivative.contDiff.contDiffAt.comp z ((wz.fderiv_right (m:=∞) (by simp)).comp z c30rSpatialProjection.contDiff.contDiffAt)
    have nsm(i:Ix4):ContDiffAt ℝ ∞ (fun x=>stationaryGraphNormalCoord G f x i) z:=by
      rw [c30rNormalDatumReadsActual];have js:ContDiffAt ℝ ∞ (c30rMetricSlope G f) z:=ContDiffAt.prodMk (f:=G) (g:=f) sharp fs
      exact (c30rNormalDataSmooth i (c30rMetricSlope G f z) (c30rPositiveGraphHasMetricUnit G f z hp) hp).comp z js
    have lv:ContDiffAt ℝ ∞ (fun x=>L x^(-(1/3):ℝ)) z:=ls.rpow_const_of_ne lp.ne'
    have ve(i:Ix4):ContDiffAt ℝ ∞ (fun x=>V x i) z:=lv.mul (nsm i)
    have du:ContDiffAt ℝ ∞ (fun x=>chartB g x (eAxis 0) (V x)) z:=by
      simp_rw [chartB_eval];exact ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>(gj i j).mul (contDiffAt_const.mul (ve j))))
    have vv(x:SpaceTimeModel):c30rGaugeOne (v x) (V x)=∑j,v x j*V x j:=by
      simp only [c30rGaugeOne,_root_.sum_apply,_root_.smul_apply,smul_eq_mul];rfl
    have vx:ContDiffAt ℝ ∞ (fun x=>c30rGaugeOne (v x) (V x)) z:=by
      simp_rw [vv];exact ContDiffAt.sum (fun j _=>(vs j).mul (ve j))
    let n:=c30rTrueRankedNormal D Q p s v f
    have all(i:Ix4):ContDiffAt ℝ ∞ (fun x=>n x i) z:=by
      change ContDiffAt ℝ ∞ (fun x=>V x i+((-c30rSourceLambda s*L x)*chartB g x (eAxis 0) (V x)-c30rGaugeOne (v x) (V x))*eAxis 0 i) z
      exact (ve i).add ((((contDiffAt_const.mul ls).mul du).sub vx).mul contDiffAt_const)
    have e:n=(fun x=>∑i,n x i • eAxis i):=funext (fun x=>(sum_smul_eAxis (n x)).symm)
    change ContDiffAt ℝ ∞ n z;rw [e];exact ContDiffAt.sum (fun i _=>(all i).smul contDiffAt_const)

#print axioms c30rGraphGaugeIsSmoothInTheSameRegister
#print axioms c30rTrueSmoothRankAndNormal
end
end EMClassification.Tod4

