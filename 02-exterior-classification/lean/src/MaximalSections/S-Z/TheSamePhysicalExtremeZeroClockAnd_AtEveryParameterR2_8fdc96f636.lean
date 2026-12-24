import C30RTod5TheTwoActualAngularIsometriesPreserveTheSameCanonicalExtremeCapAndItsTwoPhysicalDensitiesR6
import C30RTod5TheSameChargedExtremeCapConsumesItsTrueActiveLaunchAtEveryActualClosedShoulderOfItsOwnParameterFillingR6

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap WedgeEdge C30RSeatEnds ClassificationInput
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- The physical charged Gaussian and the actual Ernst data on its own
zero clock give both angular density cancellations of its sharp cap. The
two actions and both drifts are precisely the ones of the same terminal. -/
theorem c30rTod5_the_actual_charged_extreme_cap_and_its_same_canonical_zero_trace_pay_both_densitized_drifts_at_every_true_sharp_parameter
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (R₀:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet}
    (i:edgeComponents R₀.sectionSet)(D:PhysicalReferenceForOneOriginalMark R₀ i)
    (up:Bool)(T:ℝ)(tp:0<T)(per:∃v>0,∀y∈i.val,P v y=y)
    (ch:ChartedSpace Ω ↥i.val)(u:↥i.val→ℝ)(V:ℝ×↥i.val→M)(n:(z:ℝ×↥i.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R₀ P i up T ch D.P u V n 0)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (write:ℝ→↥i.val→M)(tr:↥i.val→ℝ×ℝ×ℝ)
    (lim:∀y,Tendsto (fun s:ℝ=>let z:=write s y;(Qe.a z,Qe.b z,Qe.ψ z)) atTop (𝓝 (tr y))):
    letI:=ch
    let J:=fun (r:ℝ)(z:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V z,r • n z)
    let σ:=orientedStationaryTime up 1
    ∀(A₀:(k:↥i.val)→OriginalNativeChargedHorizonRoom H J k)(Γ:↥i.val→ℝ)
      (W₀:(x:↥i.val)→TangentSpace PC x)(Φ:↥i.val×ℝ→↥i.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R₀ i D J write ch A₀ Γ W₀ Φ →
    ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val,
    X.Γ=Γ→X.γ=actualOriginalChargedTangentGramCLM A₀→
    (∀y,X.Y y=σ • mfderiv RModel PC (fun t=>D.P.eval t y) 0 (1:ℝ))→
    (∀y,X.W y=σ • W₀ y)→
    ∀s∈Icc (0:ℝ) 1,
    let k:=fun y=>actualAngularCapCanonicalFactor s (X.γ y (X.Y y) (X.Y y)) (tr y).1 (tr y).2.1 (tr y).2.2
    ∃Z:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val,
      (∀y,Z.Γ y=k y*X.Γ y ∧ Z.γ y=k y • c30rTod5NativeSharpEndScreen (X.γ y) (X.Y y) (actualAngularCapJitter s) ∧
        Z.Y y=X.Y y ∧ Z.W y=X.W y) ∧ C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation Z:=by
  classical
  letI:=ch
  letI:IsManifold PC ∞ ↥i.val:=model.2.1
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI:T2Space (edgeOf R₀.sectionSet):=inferInstanceAs (T2Space (edgeOf R₀.sectionSet))
  letI:T2Space ↥i.val:=inferInstanceAs (T2Space ↥i.val)
  obtain ⟨z,zrel⟩:=i.property
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R₀.sectionSet R₀.mixed
  letI:Nonempty ↥i.val:=⟨⟨z,(show connectedComponent z=i.val from zrel) ▸ mem_connectedComponent⟩⟩
  letI:CompactSpace ↥i.val:=isCompact_iff_compactSpace.mp (zrel ▸ (parts.2.1 z).2.1)
  letI:ConnectedSpace ↥i.val:=isConnected_iff_connectedSpace.mp (zrel ▸ (parts.2.1 z).2.2.1)
  letI:SecondCountableTopology ↥i.val:=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=↥i.val)
  letI:MeasurableSpace ↥i.val:=borel _
  letI:BorelSpace ↥i.val:=⟨rfl⟩
  intro J σ A₀ Γ W₀ Φ complete X xΓ xγ xY xW s ss
  obtain ⟨rooms,gsm,gp,pde,bal,invP,rad,read,φS,φ0,ic,add,inv,gram,perΦ,actual,comm,wr⟩:=complete
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥i.val=>D.P.eval z.1 z.2):=
    model.2.2.2.2.2.2.2.2.1
  have ntr:∀y,Tendsto (fun s:ℝ=>let z:=write s y;(N.electric z,N.magnetic z,N.twist z)) atTop (𝓝 (tr y)):=by
    simpa only [qa,qb,qψ] using lim
  obtain ⟨ts,ti,tw,_⟩:=the_original_full_field_word_remainders_on_the_genuine_extreme_end_use_the_actual_ADM_potential_trace_of_this_same_cut_clocks_positive_zero_events_on_every_real_angular_room
    N Qe qa qb qψ R₀ i up per T tp D ch u V n model cycles A₀ rooms Γ gsm gp pde rad W₀ Φ read φS φ0 ic add inv gram perΦ invP comm actual write tr wr ntr
  have Pγ(s:ℝ)(y:↥i.val)(v w:TangentSpace PC y):
     actualOriginalChargedTangentGram A₀ (D.P.eval s y) (mfderiv PC PC (D.P.eval s) y v) (mfderiv PC PC (D.P.eval s) y w)=actualOriginalChargedTangentGram A₀ y v w:=by
    have Dcov:=
      c30rTod5_the_native_gaussian_motion_tensor_equalities_hold_for_the_same_intrinsic_screen_and_drift A₀ (D.P.eval s) (ps.comp (contMDiff_const.prodMk contMDiff_id)) (by
        intro x
        let ee:=chartAt Ω x
        let yy:=D.P.eval s x
        let q:=chartAt Ω yy
        let σ₀:Ω→Ω:=q∘D.P.eval s∘ee.symm
        have xe:x∈ee.source:=mem_chart_source _ _
        have yq:yy∈q.source:=mem_chart_source _ _
        have eqp:D.P.eval s (ee.symm (ee x))=yy:=congrArg (D.P.eval s) (ee.left_inv xe)
        have eq:σ₀ (ee x)=q yy:=congrArg q eqp
        have hb:σ₀ (ee x)∈Metric.ball (q yy) (A₀ yy).d:=eq.symm ▸ Metric.mem_ball_self (A₀ yy).positive.2
        have src:=the_stationary_angle_action_of_the_original_counted_zero_gravity_end_itself_transports_all_eight_of_its_actual_charged_angular_fields R₀ i D up T ch u V n model per A₀ (fun i=>(rooms i).2) s x yy (ee x) (Metric.mem_ball_self (A₀ x).positive.2) (eqp.symm ▸ yq) hb
        have h₁:=src.2.1
        have g₁:=src.2.2.1
        change (∀v:Ω,chargedTrueScreenH (A₀ x).A (chargedGaussianAngleInjection (ee x)) v=chargedTrueScreenH (A₀ yy).A (chargedGaussianAngleInjection (σ₀ (ee x))) (fderiv ℝ σ₀ (ee x) v)) at h₁
        change (∀v w:Ω,chargedTrueScreenG (A₀ x).A (chargedGaussianAngleInjection (ee x)) v w=chargedTrueScreenG (A₀ yy).A (chargedGaussianAngleInjection (σ₀ (ee x))) (fderiv ℝ σ₀ (ee x) v) (fderiv ℝ σ₀ (ee x) w)) at g₁
        rw [eq] at h₁ g₁
        exact ⟨h₁,g₁⟩)
    exact ((c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical A₀ (D.P.eval s y) _ _).symm.trans (Dcov.2 y v w)).trans (c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical A₀ y v w)
  let Wflow:StationaryFlow ↥i.val:=
    ⟨fun t y=>Φ (y,t),φ0,fun a b y=>by
      change Φ (y,a+b)=Φ (Φ (y,b),a)
      rw [add_comm]
      exact add y b a⟩
  have ws:ContMDiff (RModel.prod PC) PC ∞ (fun q:ℝ×↥i.val=>Wflow.eval q.1 q.2):=
    φS.comp (contMDiff_snd.prodMk contMDiff_fst)
  have pCov:C30RTod5CapActionPreservesItsLiteralShape X D.P:=by
    constructor
    · intro t y
      rw [xΓ]
      exact invP t y
    · intro t y v w
      rw [xγ]
      exact Pγ t y v w
  have wCov:C30RTod5CapActionPreservesItsLiteralShape X Wflow:=by
    constructor
    · intro t y
      rw [xΓ]
      exact inv t y
    · intro t y v w
      rw [xγ]
      exact gram t y v w
  have wr(y:↥i.val):X.W y=σ • mfderiv RModel PC (fun t=>Wflow.eval t y) 0 (1:ℝ):=by
    have v:=DFunLike.congr_fun (ic y 0).mfderiv (1:ℝ)
    change mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)=(1:ℝ) • W₀ (Φ (y,0)) at v
    rw [one_smul,φ0 y] at v
    rw [xW y]
    exact congrArg (fun a:Ω=>σ • a) v.symm
  exact c30rTod5_the_same_two_commuting_angular_flows_preserve_their_original_canonical_sharp_cap_and_its_two_exact_density_cancellations
    X D.P Wflow σ σ ps ws pCov wCov xY wr (fun r t y=>(comm r t y).symm) tr ts ti tw s ss

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_charged_extreme_cap_and_its_same_canonical_zero_trace_pay_both_densitized_drifts_at_every_true_sharp_parameter
