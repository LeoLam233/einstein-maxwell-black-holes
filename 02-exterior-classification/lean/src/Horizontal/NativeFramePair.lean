import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalGenuineGram
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rRankAtOriginalVectorBilinear (g A:Cov2) (z:SpaceTimeModel) (b:V4) (d:ℝ)
    (eq:A z=actualRankMetric (g z) stationTime b d) (u v:SpaceTimeModel):
    chartB A z u v=d*chartB g z (c30rCoordinateRankLift b d u) (c30rCoordinateRankLift b d v) := by
  let P:=c30rCoordinateRankLift b d
  have mat:fluxTransferMatrix P=actualRankA stationTime b d:=by
    ext i j
    rw [fluxTransferMatrix_apply]
    change (eAxis j+(d⁻¹*c30rGaugeOne b (eAxis j)) • eAxis 0) i=_
    rw [c30rGaugeOne_axis]
    simp only [actualRankA,Matrix.add_apply,rankTerm_slot,Matrix.one_apply,stationTime]
    change (if i=j then 1 else 0)+(d⁻¹*b j)*(if i=0 then 1 else 0)=_
    by_cases hi:i=0 <;> simp [hi,eq_comm,div_eq_mul_inv,mul_comm]
  have rows (i j:Ix4):chartB A z (eAxis i) (eAxis j)=d*chartB g z (P (eAxis i)) (P (eAxis j)):=by
    have ea (k a:Ix4):eAxis k a=if a=k then (1:ℝ) else 0:=rfl
    have Z:chartB A z (eAxis i) (eAxis j)=A z i j:=by rw [chartB_eval];simp [ea,mul_ite]
    rw [Z,eq]
    change d*((actualRankA stationTime b d).transpose*g z*actualRankA stationTime b d) i j=_
    rw [←mat];exact congrArg (fun t:ℝ=>d*t) (fluxTransferMatrix_pair g z P i j)
  change chartB A z u v=d*chartB g z (P u) (P v)
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,rows]
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj;ring

/-- Full horizontal pairings in the true common four-dimensional gauge.
This holds on arbitrary vectors, not just on the three graph columns. -/
theorem c30rTrueNativeLiftToSharpBilinear (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (norm:v z 0=1-c30rOriginalActiveD D Q p s z) (U V:SpaceTimeModel):
    let L:=c30rSourceL D Q p s z
    let E:=c30rNativeGaugeLift (c30rSourceMetric D p) z (c30rSourceLambda s) L (v z)
    let A:=c30rSourceRankField D Q p s v
    L^(-(2/3):ℝ)*chartB A z (E U) (E V)=chartB (c30rGSharpFromOriginal D Q p s) z U V := by
  intro L E A
  let y:=c30rSourceRoom D p z
  let J:SpaceTimeModel→L[ℝ]TVec y:=mfderiv STModel STModel (c30rSourceRoom D p) z
  let T:=eAxis 0
  let g:=c30rSourceMetric D p
  let l:=c30rSourceLambda s
  let q:=sharpQ l (c30rOriginalF H y)
  let d:=c30rOriginalActiveD D Q p s z
  let b:=c30rGaugeOne (v z)
  let P:=c30rCoordinateRankLift (v z) d
  have clock:J T=H.T y:=c30rSourceClockIsOriginal D p z hz
  have old (u k:SpaceTimeModel):chartB g z u k=H.g y (J u) (J k):=
    c30rNativeTensorFromActualChartRows H.g g (c30rSourceRoom D p) z (fun _ _=>rfl) u k
  have q₀:q≠0:=((sharp_parameters_positive _ _ (c30rLambda_price s hs).1 (c30rLambda_price s hs).2 hf).1).ne'
  have floor:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 y (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q y hf)
  have d₀:d≠0:=((sq_pos_of_pos floor.1).trans_le floor.2.2.1).ne'
  have bt:b T=1-d:=(c30rGaugeOne_axis (v z) 0).trans norm
  have Pread (u:SpaceTimeModel):P u=u+(b u/d) • T:=by change u+(d⁻¹*b u) • T=_;rw [div_eq_mul_inv,mul_comm]
  have tran (u:SpaceTimeModel):J (P (E u))=c30rNativeFiberRank H s y (J u):=by
    let k:=(-l*L)*chartB g z T u-b u
    have er:E u=u+k • T:=rfl
    have collapse:k+(b u+k*(1-d))/d= -(l/q*chartB g z T u):=by
      change ((-l*(d/q))*chartB g z T u-b u)+(b u+((-l*(d/q))*chartB g z T u-b u)*(1-d))/d=_
      field_simp [d₀,q₀];ring
    have pe:P (E u)=u-(l/q*chartB g z T u) • T:=by
      rw [Pread,er,b.map_add,b.map_smul,smul_eq_mul,bt,add_assoc,←add_smul,collapse,neg_smul,←sub_eq_add_neg]
    rw [pe,J.map_sub,J.map_smul,old,clock,c30rNativeRankRead]
  rw [c30rRankAtOriginalVectorBilinear g A z (v z) d rfl,c30rTrueSharpChartAllTangentRead D Q p s z hz,old]
  change L^(-(2/3):ℝ)*(d*H.g y (J (P (E U))) (J (P (E V))))=_
  rw [tran,tran,c30rNativeRankSharpCongruence Q s hs y hf]
  exact (mul_assoc _ _ _).symm

#print axioms c30rTrueNativeLiftToSharpBilinear
end
end EMClassification.Tod4


