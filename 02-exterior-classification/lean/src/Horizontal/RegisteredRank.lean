import C30RSeatHorizontalBoxFiber
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p:H.outside}

theorem c30rRegisteredDOnPhysicalFiber (W:ActualAffinePhysicalBox H p) (Q:ActualNormalizedErnstPotentials H)
    (x:SpaceTimeModel) (hx:x∈W.dom) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) :
    registeredAngleD (W.c30rU Q) (Real.arccos s) x=actualPhysicalD H Q.a Q.b Q.ψ s (c30rOriginalBoxRead W x) := by
  have cs:=Real.cos_arccos (show -1≤s by linarith only [hs.1]) hs.2
  change Complex.normSq (denominator (W.c30rU Q x) ((Real.cos (Real.arccos s):ℝ):ℂ))=_
  rw [cs]
  exact congrArg Complex.normSq (W.c30rPhysicalChi_read Q s x hx)

def c30rCoordinateRankLift (b:V4) (D:ℝ):SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  ContinuousLinearMap.id ℝ SpaceTimeModel+(D⁻¹ • c30rGaugeOne b).smulRight (eAxis 0)

private theorem c30rCoordinateRankMatrix (b:V4) (D:ℝ) : fluxTransferMatrix (c30rCoordinateRankLift b D)=actualRankA stationTime b D := by
  ext i j
  rw [fluxTransferMatrix_apply]
  change (eAxis j+(D⁻¹*c30rGaugeOne b (eAxis j)) • eAxis 0) i=_
  rw [c30rGaugeOne_axis]
  simp only [actualRankA,Matrix.add_apply,rankTerm_slot,Matrix.one_apply,stationTime]
  change (if i=j then 1 else 0)+(D⁻¹*b j)*(if i=0 then 1 else 0)=_
  by_cases hi:i=0 <;> simp [hi,eq_comm,div_eq_mul_inv,mul_comm]

theorem c30rRegisteredMetricOnTrueCoordinateLift
    (W:ActualAffinePhysicalBox H p) (Q:ActualNormalizedErnstPotentials H) (w:SpaceTimeModel→V4)
    (x:SpaceTimeModel) (hx:x∈W.dom) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (u v:SpaceTimeModel) :
    let D:=actualPhysicalD H Q.a Q.b Q.ψ s (c30rOriginalBoxRead W x)
    let A:=c30rCoordinateRankLift (w x) D
    chartB (W.c30rMetric Q w (Real.arccos s)) x u v=D*chartB W.metric x (A u) (A v) := by
  intro D A
  let G:=W.c30rMetric Q w (Real.arccos s)
  have d:registeredAngleD (W.c30rU Q) (Real.arccos s) x=D:=c30rRegisteredDOnPhysicalFiber W Q x hx s hs
  have rows (i j:Ix4):chartB G x (eAxis i) (eAxis j)=D*chartB W.metric x (A (eAxis i)) (A (eAxis j)):=by
    have ea (k a:Ix4):eAxis k a=if a=k then (1:ℝ) else 0:=rfl
    have z:chartB G x (eAxis i) (eAxis j)=G x i j:=by rw [chartB_eval];simp [ea,mul_ite]
    rw [z]
    change (actualRankMetric (W.metric x) stationTime (w x) (registeredAngleD (W.c30rU Q) (Real.arccos s) x)) i j=_
    rw [d]
    change D*((actualRankA stationTime (w x) D).transpose*(W.metric x)*actualRankA stationTime (w x) D) i j=_
    rw [←c30rCoordinateRankMatrix]
    exact congrArg (fun t:ℝ=>D*t) (fluxTransferMatrix_pair W.metric x A i j)
  change chartB G x u v=_
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,rows]
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj
  ring

#print axioms c30rRegisteredMetricOnTrueCoordinateLift
end
end EMClassification.Tod4
