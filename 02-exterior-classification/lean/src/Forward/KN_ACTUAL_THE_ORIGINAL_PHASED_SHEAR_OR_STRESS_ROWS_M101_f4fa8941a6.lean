import TOD2_FORWARD_KN_ACTUAL_THE_FULL_GAUSS_EQUATION_WITH_THE_ORIGINAL_AMBIENT_ELECTROVAC_FIELDS_IS_VALID_IN_A_REAL_NONLINEAR_SPATIAL_REPARAMETERIZA_HCA8BC7F85E_M97
import TOD2_FORWARD_KN_ACTUAL_THE_GAUSS_KILLING_SHEAR_OF_A_GENUINE_ORIGINAL_ELECTROVAC_REPRESENTATIVE_IS_COMPUTED_FROM_BOTH_ACTUAL_FIELDS_IN_ITS_SAME_STATIONARY_MOVING_HORIZONTAL_TETRAD_BEFORE_RIGIDITY_M99
import integration_tod3.StationaryActualCanonicalEinstein
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 KNConverse PairedGeometry SpinClifford StationaryRicci StationaryRotation StationaryTransform SwitchedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
local notation "E" => SpaceTimeModel

theorem kn_actual_in_one_genuine_original_Ernst_room_the_real_native_scalar_curvature_before_rigidity_already_reads_the_whole_stress_and_rotating_Killing_shear_from_its_two_own_Maxwell_fields
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F₀ H₀:E→Two) (input:ActualOriginalRotationChart Ω g Er Φ F₀ H₀)
    (safe:∀z∈Ω,0<1+g z 0 0) (W:CanonicalRotationPrimitive Ω (originalU Er) H₀) (x:E) (hx:x∈Ω)
    (h:SpatialCov2) (σ:E→SpaceModel) (e:Ix3→E→E) (n:E→E) (P:Ix3→Ix3→Ix3→E→ℝ) (A:Ix3→Ix3→E→ℝ)
    (X c:SpaceModel→V3) (K:M3) (N:ℝ) (dσ:DifferentiableAt ℝ σ x):
    let U:=originalU Er
    let t:=Real.pi/2
    let G:=registeredAngleMetric g U W.angle t
    let Z₁:=registeredAngleFirst U Φ F₀ H₀ W.angle t
    let Z₂:=registeredAngleSecond U H₀ W.angle t
    let F:=readRealTwo Z₂
    let F₁:=readRealTwo Z₁
    let Y:=fun _:E=>eAxis 0
    let q:=writtenAngleQFirst (U x) (Φ x) t
    let z:=writtenAngleQSecond (U x) t
    ∀
    (_hR : ∀ i,ContDiffAt ℝ (1+1) (e i) x)
    (_hΩ : ∀ i j,chartTrueFieldBracket (e i) (e j) x=horizontalCurvatureMatrix (c (σ x)) i j • Y x)
    (_hSplit : ∀ i j,(fun y=>normChartNabla G (e j) y (e i y)) =ᶠ[𝓝 x]
      (fun y=>(∑ b : Ix3,P i j b y • e b y)+A i j y • n y))
    (_orth : ∀ a b,chartB G x (actualHorizontalGaussFullFrame e n x a)
      (actualHorizontalGaussFullFrame e n x b)=normDFrame a b)
    (_hPS : ∀ i j k,DifferentiableAt ℝ (P i j k) x)
    (_hAS : ∀ i j,DifferentiableAt ℝ (A i j) x) (_hn : DifferentiableAt ℝ n x)
    (_hNor : ∀ i l,chartB G x (normChartNabla G n x (e i x)) (e l x)=A i l x)
    (_hSym : ∀ i j,K i j=K j i)
    (_hA : ∀ i j,A i j x=K i j+(N/2)*horizontalCurvatureMatrix (c (σ x)) i j)
    (_normal : h (σ x)=1)
    (_hN : ∀ u v,normCutIntrinsicGamma h (σ x) u v=0)
    (_hV : ∀ i,fderiv ℝ σ x (e i x)=endUnitAxis i)
    (_hG : ∀ i j,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)) (σ x))
    (_hC : ∀ i j k,DifferentiableAt ℝ (fun z=>horizontalContorsionSlot (X z) (c z) i j k) (σ x))
    (_hPt : ∀ i j k,P i j k x=actualHorizontalSpatialGammaSlots h i j k (σ x)+horizontalContorsionSlot (X (σ x)) (c (σ x)) i j k)
    (_hP : ∀ i j k,fderiv ℝ (P i j k) x=fderiv ℝ (fun z=>actualHorizontalSpatialGammaSlots h i j k (σ z)+
      horizontalContorsionSlot (X (σ z)) (c (σ z)) i j k) x)
    (_ : ∀i,chartTrueFieldBracket Y (e i) x=0),
    let J:=(normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
    0<J.det →
    let eR(B:Cov2):=sameNormalElectric (J.transpose*B x*J)
    let bR(B:Cov2):=sameNormalElectric (J.transpose*physicalPointDual (G x) (B x) 1*J)
    actualHorizontalIntrinsicScalar h (σ x)/2=
      sq3 (eR F)+sq3 (bR F)+(sq3 (eR F₁)+sq3 (bR F₁))+
      (matrixSq K-(∑ i:Ix3,K i i)^2)/2-
      actualHorizontalIntrinsicDivergence h (fun y=>cross3 (X y) (c y)) (σ x)-
      (N^2*sq3 (c (σ x))+(dot3 (X (σ x)) (c (σ x)))^2)/4+
      dot3 (c (σ x)) (z.re • bR F+qRaw q.re q.im (eR F₁) (bR F₁)-z.im • eR F):=by
  intro U t G Z₁ Z₂ F F₁ Y q z hR hΩ hSplit orth hPS hAS hn hNor hSym hA normal hN hV hG hC hPt hP station J plus
  have loc:=kn_actual_the_local_electrovac_representative_of_any_true_primitive_on_the_same_regular_original_Ernst_room_already_has_its_smooth_Lorentz_metric_and_actual_Levi_Civita_connection_at_every_native_point Ω g Er Φ F₀ H₀ input safe W
  have near:∀ᶠ y in 𝓝 x,MetricConnectionAt G y:=Filter.mem_of_superset (input.ernst.isOpen.mem_nhds hx) (fun y hy=>loc.2.2.2 y hy)
  have un:U x≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F₀ H₀ input x hx (safe x hx)
  have chi:chiAngle (U x) t≠0:=(kn_sZero_actual_angle_uses_U _).symm ▸ un
  have field(i k:Ix4):ricci G x i k=2*emStress G F x i k+2*emStress G F₁ x i k:=by
    have real:=actual_canonical_rotation_Einstein Ω g Er Φ F₀ H₀ input W t x hx chi i k
    change ricci G x i k=2*(emStress G F₁ x i k+emStress G F x i k) at real
    linarith only [real]
  obtain ⟨first,second⟩:=actual_registered_angle_alternating U Φ F₀ H₀ W.angle t x (input.Fskew x hx) (input.ernst.Hskew x hx)
  have skewReal(B:E→Two) (sk:skew (B x)) (i j:Ix4):readRealTwo B x i j= -readRealTwo B x j i:=by
    simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (sk i j)
  have gram:ηLorentzFour=J.transpose*(G x)*J:=by
    rw [actualHorizontal_eta_same_frame_metric]
    simpa only [J,Matrix.transpose_transpose,normFramePullMat] using (norm_frame_gram_from_actual_ortho G x (actualHorizontalGaussFullFrame e n x) orth).symm
  have shear:=kn_actual_the_original_horizontal_Gauss_stationary_shear_is_a_real_normal_Maxwell_row_of_the_same_integrated_electrovac_chart_not_a_separate_hypothesis_on_the_original_spinor_or_scalar_curvature Ω g Er Φ F₀ H₀ input safe W x hx e n station plus gram
  exact kn_actual_the_entire_contracted_electrovac_Gauss_identity_in_a_genuine_nonlinear_original_quotient_normal_coordinate_with_the_same_ambient_fields G F F₁ h σ e n Y P A X c K N z.im z.re q.re q.im x dσ (loc.2.2.2 x hx) near hR hΩ hSplit orth hPS hAS hn hNor hSym hA normal hN hV hG hC hPt hP 1 (Or.inl rfl) (loc.2.1 x hx) (by simpa only [one_mul] using plus) field (skewReal Z₂ second) (skewReal Z₁ first) shear

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_in_one_genuine_original_Ernst_room_the_real_native_scalar_curvature_before_rigidity_already_reads_the_whole_stress_and_rotating_Killing_shear_from_its_two_own_Maxwell_fields
