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



/-- The time slot of the measured rank metric is the actual old
Killing norm divided by D, regardless of whether T is null. -/
theorem c30rRankedKillingClockReadsTheVerySameOldOriginalNorm
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (norm:v z 0=1-c30rOriginalActiveD D Q p s z):
    let A:=c30rSourceRankField D Q p s v
    let Y:=Real.sqrt (1-s^2) • eAxis 0
    (-(chartB A z Y Y))=(1-s^2)*c30rOriginalF H (c30rSourceRoom D p z)/c30rOriginalActiveD D Q p s z := by
  intro A Y
  let g:=c30rSourceMetric D p
  let d:=c30rOriginalActiveD D Q p s z
  let f:=c30rOriginalF H (c30rSourceRoom D p z)
  let a:=Real.sqrt (1-s^2)
  have pd:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 _ (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
  have dp:0<d:=(sq_pos_of_pos pd.1).trans_le pd.2.2.1
  have d0:∑i:Ix4,stationTime i*v z i=1-d:=by simpa [Fin.sum_univ_succ,stationTime] using norm
  have fl(B:R4):stationaryFlat B stationTime 0=B 0 0:=by simp [stationaryFlat,Matrix.vecMul,dotProduct,stationTime,Fin.sum_univ_succ]
  have old:g z 0 0= -f:=by
    have oc:sharpNorm (g z) stationTime=f:=c30rSourceMetricClock D p z hz
    simpa [sharpNorm,stationTime,Matrix.mulVec,dotProduct,ite_mul,mul_ite] using congrArg Neg.neg oc
  have no:stationaryNorm (g z) stationTime=f:=by simp [stationaryNorm,stationaryFlat,Matrix.vecMul,dotProduct,stationTime,Fin.sum_univ_succ,old]
  have ck:=congrFun (actual_rank_Killing_flat (g z) stationTime (v z) d dp.ne' d0) 0
  change stationaryFlat (A z) stationTime 0=stationaryFlat (g z) stationTime 0-stationaryNorm (g z) stationTime*v z 0/d at ck
  rw [fl,fl,old,no,norm] at ck;change A z 0 0= -f-f*(1-d)/d at ck
  have a2:a^2=1-s^2:=Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤1+s by linarith only [hs.1])])
  change -chartB A z (a • eAxis 0) (a • eAxis 0)=(1-s^2)*f/d
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,chartB_axes,ck]
  rw [←a2];field_simp [dp.ne'];ring

#print axioms c30rRankedKillingClockReadsTheVerySameOldOriginalNorm
end
end EMClassification.Tod4

