import TOD2_REALIZATION_MP_TRUE_ANALYTIC_SIGNED_FACTOR_R3
import TOD2_REALIZATION_MP_EXACT_SIGNED_METRIC_R2

/-! The original signed MP metric coefficients themselves are
real analytic through each actual root with the analytic
finite-centre factor.  We also produce the real reciprocal
potential on the same regular chart. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 4250
set_option maxHeartbeats 2100000
namespace MPCenters
variable {k : ℕ}

def mpSignedActualPotentialScalar (P : MPCenters k) (i : Fin k) (x : ℝ×Spatial) : ℝ :=
  x.1/P.mpSignedCollarDenominator i x

theorem mpSignedActualPotentialScalar_at_same_exterior
    (P : MPCenters k) (i : Fin k) (r : ℝ) (n : Spatial) (hr : 0<r)
    (hn : spatialDot n n=1) (sep : ∀j,P.actualMPBlowupPosition i r n≠P.center j) :
    P.mpSignedActualPotentialScalar i (r,n)=
      (P.H ⟨P.actualMPBlowupPosition i r n,sep⟩)⁻¹ := by
  have N := P.actualMP_harmonic_factor_exact_blowup i r n hr hn sep
  have E : P.H ⟨P.actualMPBlowupPosition i r n,sep⟩=P.mpSignedCollarDenominator i (r,n)/r := by
    rw [N]
    unfold mpSignedCollarDenominator mpCollarRegular
    dsimp only
    field_simp [hr.ne']
  rw [E,inv_div]
  rfl

theorem mpSignedActual_four_metric_and_potential_analytic
    (P : MPCenters k) (i : Fin k) (ε : ℝ) (n : Spatial) (hm : P.mass i≠0) :
    AnalyticAt ℝ (P.mpSignedCollarMetricTime i) (0,n) ∧
    AnalyticAt ℝ (P.mpSignedCollarMetricCross i ε) (0,n) ∧
    AnalyticAt ℝ (P.mpSignedCollarMetricRadial i) (0,n) ∧
    AnalyticAt ℝ (P.mpSignedCollarMetricAngular i) (0,n) ∧
    AnalyticAt ℝ (P.mpSignedActualPotentialScalar i) (0,n) := by
  let x := ((0:ℝ),n)
  let h := fun y:ℝ×Spatial=>P.actualMPRegularSignedFactor i y.1 y.2
  let L := P.mpSignedCollarLeading i
  let A := P.mpSignedCollarDenominator i
  have X : AnalyticAt ℝ (Prod.fst:ℝ×Spatial→ℝ) x :=
    (ContinuousLinearMap.fst ℝ ℝ Spatial).analyticAt x
  have H : AnalyticAt ℝ h x := P.actualMPRegularSignedFactor_at_horizon_analytic i n
  have leading : AnalyticAt ℝ L x :=
    analyticAt_const.add (X.mul analyticAt_const)
  have denom : AnalyticAt ℝ A x :=
    (analyticAt_const.add (X.mul analyticAt_const)).add ((X.pow 2).mul H)
  have p : A x≠0 := by simpa [A,x,mpSignedCollarDenominator,mpCollarRegular] using hm
  have I : AnalyticAt ℝ (P.mpSignedActualPotentialScalar i) x := X.div denom p
  have t : AnalyticAt ℝ (P.mpSignedCollarMetricTime i) x := (I.pow 2).neg
  have cross : AnalyticAt ℝ (P.mpSignedCollarMetricCross i ε) x :=
    analyticAt_const.mul ((leading.div denom p).pow 2)
  have radial : AnalyticAt ℝ (P.mpSignedCollarMetricRadial i) x := by
    change AnalyticAt ℝ (fun y=>h y*(A y+L y)*(A y^2+L y^2)/(A y)^2) x
    exact ((H.mul (denom.add leading)).mul ((denom.pow 2).add (leading.pow 2))).div
      (denom.pow 2) (pow_ne_zero _ p)
  exact ⟨t,cross,radial,denom.pow 2,I⟩

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.mpSignedActualPotentialScalar_at_same_exterior
#print axioms EMClassification.MPCenters.mpSignedActual_four_metric_and_potential_analytic

