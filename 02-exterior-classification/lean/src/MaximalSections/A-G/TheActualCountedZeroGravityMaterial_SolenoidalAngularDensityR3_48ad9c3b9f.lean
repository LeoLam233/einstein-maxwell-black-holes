import C30RTod5TheOneOriginalAngularActionAveragesItsOwnPositiveSolenoidalDensityWithoutChangingTheTrueChargedHorizonOrItsMeasureR2
import C30RTod5TheSameTrueCountedDegenerateHorizonHasOneEverywherePositiveSmoothSolenoidalAngularDensityBeforeStationaryAveragingR2
import C30RTod5TheOldNativeStationaryTensorRowsActOnTheSameGenuineIntrinsicChargedMetricAndDriftR3
import C30RSeatEndsEveryStationaryTimeOfTheSameActuallyCountedZeroGravityReferencePreservesTheVeryEightOriginalAngularFieldsOfItsPhysicalRadialLimitR4

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge ClassificationInput Tod3.Recovery Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "D₄" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D₄ M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The stationary-invariant positive density of one actual counted
zero-gravity end. The measure, Maxwell fields, angular metric,
stationary action and Gaussian writer all come from the same input. -/
theorem c30rTod5_the_original_zero_gravity_counted_end_has_its_own_C_infinity_positive_stationary_solenoidal_density_on_its_actual_angle
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
    (up:Bool)(T:ℝ)(ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
    (period:∃t>0,∀y∈c.val,F t y=y):
    letI:=ch
    letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
    let Q:=if up then H else H.horizonTimeReverse
    let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
    ∀ A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
      (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧
        originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
      ∃ Γ:↥c.val→ℝ,ContMDiff I₂ I₁ ∞ Γ ∧ (∀x,0<Γ x) ∧
        (∀s x,Γ (D.P.eval s x)=Γ x) ∧ ActualOriginalScreenSolenoidalDensity A Γ := by
  classical
  letI : ChartedSpace Ω ↥c.val:=ch
  letI : IsManifold I₂ ∞ ↥c.val:=model.2.1
  dsimp only
  intro A owns
  letI : T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨x,xc⟩:=c.property
  have comp:IsCompact c.val:=by
    rw [←xc]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).2.1 x).2.1
  letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp comp
  letI :ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (xc ▸ isConnected_connectedComponent)
  letI :MeasurableSpace ↥c.val:=borel _
  letI :BorelSpace ↥c.val:=⟨rfl⟩
  letI :SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=↥c.val)
  obtain ⟨B,metric⟩:=c30rTod5_the_same_actual_charged_angular_book_can_be_chosen_with_its_literal_native_gram A
  obtain ⟨f,fs,fp,fd⟩:=c30rTod5_the_same_actual_degenerate_screen_owns_its_everywhere_positive_smooth_solenoidal_density A B (fun i=>(owns i).1)
  have checked:=model
  obtain ⟨_,_,account,_,_,_,_,_,Ps,_,_,_,_,_,_,_,_,_,δ,dp,fly⟩:=checked
  obtain ⟨t₀,t₀p,fix⟩:=period
  have periodP(x:↥c.val):D.P.eval t₀ x=x:=by
    have h(x:↥c.val):D.P.eval (orientedStationaryTime up t₀) x=x:=by
      apply Subtype.ext
      rw [account]
      have eq:orientedStationaryTime up (orientedStationaryTime up t₀)=t₀:=by cases up <;> simp [orientedStationaryTime]
      rw [eq]
      exact fix _ x.property
    cases up
    · have h':∀x:↥c.val,D.P.eval (-t₀) x=x:=by simpa [orientedStationaryTime] using h
      calc
        D.P.eval t₀ x = D.P.eval t₀ (D.P.eval (-t₀) x):=congrArg (D.P.eval t₀) (h' x).symm
        _=D.P.eval (t₀+-t₀) x:=(D.P.add _ _ x).symm
        _=x:=by simp [D.P.zero]
    · simpa [orientedStationaryTime] using h x
  have preserved(s:ℝ):=
    c30rTod5_the_native_gaussian_motion_tensor_equalities_hold_for_the_same_intrinsic_screen_and_drift
      A (D.P.eval s) (Ps.comp (contMDiff_const.prodMk contMDiff_id)) (by
        intro x
        let e:=chartAt Ω x
        let y:=D.P.eval s x
        let q:=chartAt Ω y
        let σ:Ω→Ω:=q∘D.P.eval s∘e.symm
        have xe:x∈e.source:=mem_chart_source _ _
        have yq:y∈q.source:=mem_chart_source _ _
        have eqp:D.P.eval s (e.symm (e x))=y:=congrArg (D.P.eval s) (e.left_inv xe)
        have eq:σ (e x)=q y:=congrArg q eqp
        have hb:σ (e x)∈Metric.ball (q y) (A y).d:=eq.symm ▸ Metric.mem_ball_self (A y).positive.2
        have L:=the_stationary_angle_action_of_the_original_counted_zero_gravity_end_itself_transports_all_eight_of_its_actual_charged_angular_fields
          R c D up T ch u V N model ⟨t₀,t₀p,fix⟩ A (fun i=>(owns i).2) s x y (e x)
          (Metric.mem_ball_self (A x).positive.2) (eqp.symm ▸ yq) hb
        have H₁:=L.2.1
        have g₁:=L.2.2.1
        change (∀v:Ω,chargedTrueScreenH (A x).A (chargedGaussianAngleInjection (e x)) v=
          chargedTrueScreenH (A y).A (chargedGaussianAngleInjection (σ (e x))) (fderiv ℝ σ (e x) v)) at H₁
        change (∀v w:Ω,chargedTrueScreenG (A x).A (chargedGaussianAngleInjection (e x)) v w=
          chargedTrueScreenG (A y).A (chargedGaussianAngleInjection (σ (e x))) (fderiv ℝ σ (e x) v) (fderiv ℝ σ (e x) w)) at g₁
        rw [eq] at H₁ g₁
        exact ⟨H₁,g₁⟩)
  have out:=c30rTod5_the_actual_stationary_period_produces_one_smooth_positive_invariant_solenoidal_density_on_its_same_charged_screen
    A B (fun i=>(owns i).1) metric D.P.eval t₀ t₀p D.P.zero D.P.add periodP Ps
    (fun s=>(preserved s).2) (fun s=>(preserved s).1) f fs fp fd
  exact ⟨c30rTod5ActualPositivePeriodAngularMean D.P.eval t₀ f,out⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_zero_gravity_counted_end_has_its_own_C_infinity_positive_stationary_solenoidal_density_on_its_actual_angle