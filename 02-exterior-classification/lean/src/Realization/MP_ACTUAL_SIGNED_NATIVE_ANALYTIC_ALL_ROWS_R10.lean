import TOD2_REALIZATION_MP_ACTUAL_SIGNED_WHOLE_FARADAY_PULL_R5
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The actual MP signed collar fields are analytic all the way
through their regular chart, including the true weighted angular
Faraday term and arbitrary analytic true tangent columns. -/
namespace EMClassification.MPCenters
open Set Function Filter KNConverse
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {k:ℕ}
local notation "W" => KNModelVelocity

theorem mp_actual_signed_all_metric_potential_weighted_angular_analyticAt
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:ℝ×Spatial)
    (non:P.mpSignedCollarDenominator i x≠0)
    (Sep:∀j:Fin k,j≠i→P.actualMPBlowupPosition i x.1 x.2≠P.center j) :
    AnalyticAt ℝ (P.mpSignedCollarMetricTime i) x ∧
    AnalyticAt ℝ (P.mpSignedCollarMetricCross i ε) x ∧
    AnalyticAt ℝ (P.mpSignedCollarMetricRadial i) x ∧
    AnalyticAt ℝ (P.mpSignedCollarMetricAngular i) x ∧
    AnalyticAt ℝ (P.mpSignedActualPotentialScalar i) x ∧
    AnalyticAt ℝ (fun w=> -w.1*(P.mpSignedCollarLeading i w)^2/(P.mpSignedCollarDenominator i w)^2) x ∧
    AnalyticAt ℝ (fderiv ℝ (fun y:ℝ×Spatial=>P.actualMPRegularSignedFactor i y.1 y.2)) x := by
  let h:=fun y:ℝ×Spatial=>P.actualMPRegularSignedFactor i y.1 y.2
  let L:=P.mpSignedCollarLeading i
  let A:=P.mpSignedCollarDenominator i
  have X : AnalyticAt ℝ (Prod.fst:ℝ×Spatial→ℝ) x:=
    (ContinuousLinearMap.fst ℝ ℝ Spatial).analyticAt x
  have H : AnalyticAt ℝ h x := P.actualMPRegularSignedFactor_analyticAt i x Sep
  have leading : AnalyticAt ℝ L x:=analyticAt_const.add (X.mul analyticAt_const)
  have den : AnalyticAt ℝ A x:=
    (analyticAt_const.add (X.mul analyticAt_const)).add ((X.pow 2).mul H)
  have I : AnalyticAt ℝ (P.mpSignedActualPotentialScalar i) x := X.div den non
  have t : AnalyticAt ℝ (P.mpSignedCollarMetricTime i) x := (I.pow 2).neg
  have cross : AnalyticAt ℝ (P.mpSignedCollarMetricCross i ε) x :=
    analyticAt_const.mul ((leading.div den non).pow 2)
  have radial : AnalyticAt ℝ (P.mpSignedCollarMetricRadial i) x := by
    change AnalyticAt ℝ (fun y=>h y*(A y+L y)*(A y^2+L y^2)/(A y)^2) x
    exact ((H.mul (den.add leading)).mul ((den.pow 2).add (leading.pow 2))).div
      (den.pow 2) (pow_ne_zero _ non)
  exact ⟨t,cross,radial,den.pow 2,I,((X.neg.mul (leading.pow 2)).div (den.pow 2)
    (pow_ne_zero _ non)),H.fderiv⟩

theorem mp_actual_signed_native_metric_and_Faraday_analytic_along_same_moving_columns
    {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:Y) (q:Y→ℝ×Spatial)
    (U V:Y→W) (qA:AnalyticAt ℝ q x) (UA:AnalyticAt ℝ U x) (VA:AnalyticAt ℝ V x)
    (non:P.mpSignedCollarDenominator i (q x)≠0)
    (Sep:∀j:Fin k,j≠i→P.actualMPBlowupPosition i (q x).1 (q x).2≠P.center j) :
    AnalyticAt ℝ (fun y=>P.mpActualSignedNativeMetric i ε (q y) (U y) (V y)) x∧
    AnalyticAt ℝ (fun y=>P.mpActualSignedNativeFaraday i ε (q y) (U y) (V y)) x := by
  obtain ⟨T,C,R,A,I,hW,D⟩:=P.mp_actual_signed_all_metric_potential_weighted_angular_analyticAt i ε (q x) non Sep
  have u0 : AnalyticAt ℝ (fun y=>(U y).1.1) x:=(knActualVelocityTime.analyticAt _).comp UA
  have u1 : AnalyticAt ℝ (fun y=>(U y).1.2) x:=(knActualVelocityRadius.analyticAt _).comp UA
  have v0 : AnalyticAt ℝ (fun y=>(V y).1.1) x:=(knActualVelocityTime.analyticAt _).comp VA
  have v1 : AnalyticAt ℝ (fun y=>(V y).1.2) x:=(knActualVelocityRadius.analyticAt _).comp VA
  have us : AnalyticAt ℝ (fun y=>(U y).2) x :=
    ((ContinuousLinearMap.snd ℝ (ℝ×ℝ) Spatial).analyticAt _).comp UA
  have vs : AnalyticAt ℝ (fun y=>(V y).2) x :=
    ((ContinuousLinearMap.snd ℝ (ℝ×ℝ) Spatial).analyticAt _).comp VA
  have dot : AnalyticAt ℝ (fun y=>spatialDot (U y).2 (V y).2) x := by
    have H (j:Ix3) : AnalyticAt ℝ (fun y=>(U y).2 j*(V y).2 j) x :=
      (((ContinuousLinearMap.proj (R:=ℝ) j : Spatial→L[ℝ]ℝ).analyticAt _).comp us).mul
        (((ContinuousLinearMap.proj (R:=ℝ) j : Spatial→L[ℝ]ℝ).analyticAt _).comp vs)
    unfold spatialDot
    simp only [Fin.sum_univ_three]
    exact ((H 0).add (H 1)).add (H 2)
  have C₀ : AnalyticAt ℝ (fun y=>((U y).1.2,(U y).2)) x:=u1.prod us
  have C₁ : AnalyticAt ℝ (fun y=>((V y).1.2,(V y).2)) x:=v1.prod vs
  have W₀ : AnalyticAt ℝ (fun y=>((0:ℝ),(U y).2)) x:=analyticAt_const.prod us
  have W₁ : AnalyticAt ℝ (fun y=>((0:ℝ),(V y).2)) x:=analyticAt_const.prod vs
  have ev (G:Y→(ℝ×Spatial)→L[ℝ]ℝ) (z:Y→ℝ×Spatial)
      (GA:AnalyticAt ℝ G x) (ZA:AnalyticAt ℝ z x) : AnalyticAt ℝ (fun y=>G y (z y)) x := by
    let L : (ℝ×Spatial)→L[ℝ] ((ℝ×Spatial)→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ
    have A : AnalyticAt ℝ (fun w:(ℝ×Spatial)×((ℝ×Spatial)→L[ℝ]ℝ)=>w.2 w.1) (z x,G x) :=
      L.analyticAt_bilinear (z x,G x)
    exact AnalyticAt.comp₂ (f:=z) (g:=G) A ZA GA
  constructor
  · unfold mpActualSignedNativeMetric mpSignedActualRadialTime
    exact (((((T.comp qA).mul u0).mul v0).add
      ((C.comp qA).mul ((u0.mul v1).add (u1.mul v0)))).add
      (((R.comp qA).mul u1).mul v1)).add ((A.comp qA).mul dot)
  · have dI : AnalyticAt ℝ (fderiv ℝ (P.mpSignedActualPotentialScalar i)) (q x) := I.fderiv
    have K : AnalyticAt ℝ (fun y=>fderiv ℝ (P.mpSignedActualPotentialScalar i) (q y)) x := dI.comp qA
    have k₀ := (ev _ _ K C₀).mul v0
    have k₁ := (ev _ _ K C₁).mul u0
    have w₀ := (hW.comp qA).mul (ev _ _ (D.comp qA) W₀)
    have w₁ := (hW.comp qA).mul (ev _ _ (D.comp qA) W₁)
    have eA : AnalyticAt ℝ (fun _:Y=>ε) x:=analyticAt_const
    have Q := (k₀.sub k₁).sub (eA.mul ((w₀.mul v1).sub (w₁.mul u1)))
    unfold mpActualSignedNativeFaraday mpActualSignedWeightedAngular mpActualRegularAngularJet
    apply Q.congr
    filter_upwards with y
    simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
    ring

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_signed_all_metric_potential_weighted_angular_analyticAt
#print axioms EMClassification.MPCenters.mp_actual_signed_native_metric_and_Faraday_analytic_along_same_moving_columns
