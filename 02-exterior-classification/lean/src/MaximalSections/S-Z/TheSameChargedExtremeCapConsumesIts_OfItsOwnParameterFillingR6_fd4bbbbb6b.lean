import C30RTod5TheSameOriginalCofinalCutPaysAllItsPositiveGravityShouldersFromTheRegisteredAngularCapFamilyR3
import C30RTod5TheAlreadySelectedChargedExtremeCapSuppliesItsWholeOriginalFlightAndItsTrueNonlinearActiveLaunchCover
import C30RTod5TheMeasuredExtremeLaunchAlreadyPaysTheExactNativeDriftOfItsSameClosedShoulderWithoutReprovingTheGeometricJetBook
import C30RTod6TheGenuineInstalledCapSeedOfOneTruncationRestrictsToItsOldParameterInPlaceWithExactlyTheSameWrittenFieldsOnTheSameTwoPages

namespace EMClassification.Tod4
open Set Function Filter Topology MeasureTheory C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local instance : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "I" => edgeComponents R₀.sectionSet
private abbrev c30rTod5ChosenChargedAngle (R:OriginalC30RSignedDegreeSection H) (i:edgeComponents R.sectionSet) := Subtype i.val
local notation "Y" => (c30rTod5ChosenChargedAngle R₀)
local notation "Idx" => Option I
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel («I»:=I))
local notation "Aw" => (Sigma (C30RTod5SharpRimAngle Y))

set_option maxHeartbeats 0 in
/-- The actual measured extreme launch meets the exact closed shoulder
of the same filled double. It uses the real shoulder chart and the
genuine original Gaussian transport, with its two angular velocities.
The angular rank rows only need to hold on the actual chart target. -/
theorem c30rTod5_the_same_actual_extreme_chart_installs_its_true_physical_time_minus_both_angular_velocities_on_every_closed_shoulder
    [Fintype I](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (P₀:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)
    (i:I)[CompactSpace ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R₀ i)(up:Bool)(T:ℝ)(tp:0<T)(per:∃v>0,∀y∈i.val,P₀ v y=y)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (u:↥i.val→ℝ)(V:ℝ×↥i.val→M)(n:(z:ℝ×↥i.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R₀ P₀ i up T (B.ch (some i)) D.P u V n 0)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (write:ℝ→↥i.val→M)(tr:↥i.val→ℝ×ℝ×ℝ)
    (lim:∀y,Tendsto (fun s:ℝ=>let z:=write s y;(Qe.a z,Qe.b z,Qe.ψ z)) atTop (𝓝 (tr y)))
    (l:ℝ)(zero:∀s>l,∀y,(N.product (0,(B.log (some i)).symm (s,y))).val=write s y):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=B.ch
    letI (k:I):ChartedSpace Ω ↥k.val:=B.ch (some k)
    letI:IsManifold PC ∞ ↥i.val:=model.2.1
    let J:=fun (r:ℝ)(z:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V z,r • n z)
    let σ:=orientedStationaryTime up 1
    ∀(A₀:(j:↥i.val)→OriginalNativeChargedHorizonRoom H J j)(Γ:↥i.val→ℝ)
      (W₀:(x:↥i.val)→TangentSpace PC x)(Φ:↥i.val×ℝ→↥i.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R₀ i D J write (B.ch (some i)) A₀ Γ W₀ Φ→
    ∃η>0, ∀(c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(φ:Idx→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius B.log c φ)
      (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx){band:Set ℝ}
      (P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (one:1∈band)(bandIn:band⊆Icc (0:ℝ) 1)
      (g:ℝ)(gp:0<g)(late:c30rTod5OriginalRatioScale false (c (some i))<η),
    let O:=c30rTod6TheOldAngleOfThisSamePositiveParameterFilling P one
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)→
    R.label=Sigma.fst→
    (∀t,p (some i) t=g*(Real.exp (-t)-Real.exp (-(c (some i)))))→
    (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
    P.kind (some i)=.degenerate→P.gapUnits (some i)=g→P.timeUnits (some i)=1→
    P.scale (some i)=c30rTod5OriginalRatioScale false (c (some i))→
    R.lo (some i)=g*c30rTod5OriginalRatioScale false (c (some i))/4→
    R.hi (some i)=3*g*c30rTod5OriginalRatioScale false (c (some i))/4→
    (∀(j:↥i.val)(y:↥i.val),y∈(B.angle (some i) j).source→
      let a:Aw:=⟨some i,j⟩
      let θ:OpenPartialHomeomorph ↥i.val Ω:=B.angle (some i) j
      O.Γ a (1,θ y)=Γ y ∧
      (∀v w:Ω,O.γ a (1,θ y) v w=actualOriginalChargedTangentGram A₀ y
        (mfderiv PC PC θ.symm (θ y) v) (mfderiv PC PC θ.symm (θ y) w)) ∧
      O.Y a (1,θ y)=σ • deriv (fun t:ℝ=>θ (D.P.eval t y)) 0 ∧
      O.W a (1,θ y)=σ • mfderiv PC PC θ y (mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)))→
    (∀s∈band,∀(j:↥i.val) β,β∈(B.angle (some i) j).target→
      let a:Aw:=⟨some i,j⟩
      let g:=O.γ a (1,β)
      let v:=O.Y a (1,β)
      let u:=tr ((B.angle (some i) j).symm β)
      let h:=actualAngularCapCanonicalFactor s (g v v) u.1 u.2.1 u.2.2
      P.Γ a (s,β)=h*O.Γ a (1,β) ∧ P.γ a (s,β)=h • c30rTod5NativeSharpEndScreen g v (actualAngularCapJitter s) ∧
      P.Y a (s,β)=O.Y a (1,β) ∧ P.W a (s,β)=O.W a (1,β))→
    ∀ old terminal,C30RTod5OneActualClosedShoulderPaysItsPhase N Qe (B:=B) P W old terminal (some i):=by
  classical
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=B.ch
  letI (k:I):ChartedSpace Ω ↥k.val:=B.ch (some k)
  letI:IsManifold PC ∞ ↥i.val:=model.2.1
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI:T2Space (edgeOf R₀.sectionSet):=inferInstanceAs (T2Space (edgeOf R₀.sectionSet))
  letI:T2Space ↥i.val:=inferInstanceAs (T2Space ↥i.val)
  obtain ⟨z,zrel⟩:=i.property
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R₀.sectionSet R₀.mixed
  letI:Nonempty ↥i.val:=⟨⟨z,(show connectedComponent z=i.val from zrel) ▸ mem_connectedComponent⟩⟩
  letI:ConnectedSpace ↥i.val:=isConnected_iff_connectedSpace.mp (zrel ▸ (parts.2.1 z).2.2.1)
  letI:SecondCountableTopology ↥i.val:=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=↥i.val)
  letI:MeasurableSpace ↥i.val:=borel _
  letI:BorelSpace ↥i.val:=⟨rfl⟩
  intro J σ A₀ Γ W₀ Φ complete
  obtain ⟨⟨η,ηp,fly⟩,uniform⟩:=c30rTod5_the_same_selected_extreme_reader_pays_its_original_full_time_flight_and_a_uniform_measured_nonlinear_switch_cover
    N Qe qa qb qψ R₀ i D up T tp per (B.ch (some i)) u V n model cycles write tr lim A₀ Γ W₀ Φ complete
  obtain ⟨rooms,gsm,gp,pde,bal,invP,rad,read,φS,φ0,ic,add,inv,gram,perΦ,actual,comm,wr⟩:=complete
  have σ2:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have ori(t:ℝ):orientedStationaryTime up t=σ*t:=by cases up <;> simp [σ,orientedStationaryTime]
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥i.val=>D.P.eval z.1 z.2):=
    model.2.2.2.2.2.2.2.2.1
  have ws:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥i.val=>Φ (z.2,z.1)):=
    φS.comp (contMDiff_snd.prodMk contMDiff_fst)
  have event(s:ℝ)(ds:l<s)(y:↥i.val):
    (N.product (0,(B.log (some i)).symm (s,y))).val=J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)):=
      (zero s ds y).trans (wr s y)
  have ntr:∀y,Tendsto (fun s:ℝ=>let z:=write s y;(N.electric z,N.magnetic z,N.twist z)) atTop (𝓝 (tr y)):=by
    simpa only [qa,qb,qψ] using lim
  obtain ⟨_,ti,_,_⟩:=the_original_full_field_word_remainders_on_the_genuine_extreme_end_use_the_actual_ADM_potential_trace_of_this_same_cut_clocks_positive_zero_events_on_every_real_angular_room
    N Qe qa qb qψ R₀ i up per T tp D (B.ch (some i)) u V n model cycles A₀ rooms Γ gsm gp pde rad W₀ Φ read φS φ0 ic add inv gram perΦ invP comm actual write tr wr ntr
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
        have src:=the_stationary_angle_action_of_the_original_counted_zero_gravity_end_itself_transports_all_eight_of_its_actual_charged_angular_fields R₀ i D up T (B.ch (some i)) u V n model per A₀ (fun i=>(rooms i).2) s x yy (ee x) (Metric.mem_ball_self (A₀ x).positive.2) (eqp.symm ▸ yq) hb
        have h₁:=src.2.1
        have g₁:=src.2.2.1
        change (∀v:Ω,chargedTrueScreenH (A₀ x).A (chargedGaussianAngleInjection (ee x)) v=chargedTrueScreenH (A₀ yy).A (chargedGaussianAngleInjection (σ₀ (ee x))) (fderiv ℝ σ₀ (ee x) v)) at h₁
        change (∀v w:Ω,chargedTrueScreenG (A₀ x).A (chargedGaussianAngleInjection (ee x)) v w=chargedTrueScreenG (A₀ yy).A (chargedGaussianAngleInjection (σ₀ (ee x))) (fderiv ℝ σ₀ (ee x) v) (fderiv ℝ σ₀ (ee x) w)) at g₁
        rw [eq] at h₁ g₁
        exact ⟨h₁,g₁⟩)
    exact ((c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical A₀ (D.P.eval s y) _ _).symm.trans (Dcov.2 y v w)).trans (c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical A₀ y v w)
  have wrift(k:↥i.val)(y:↥i.val)(yy:y∈(chartAt Ω k).source)
      (ball:chartAt Ω k y∈Metric.ball (chartAt Ω k k) (A₀ k).d):
      mfderiv PC PC (chartAt Ω k) y (mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ))=
        chargedNativePhysicalDriftVector (A₀ k).A (Γ∘(chartAt Ω k).symm) (chartAt Ω k y):=by
    have v:=DFunLike.congr_fun (ic y 0).mfderiv (1:ℝ)
    change mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)=(1:ℝ) • W₀ (Φ (y,0)) at v
    rw [one_smul,φ0 y] at v
    exact (congrArg (fun z:TangentSpace PC y=>mfderiv PC PC (chartAt Ω k : ↥i.val→Ω) y z) v).trans (read k y yy ball)
  obtain ⟨cover,d,_,_,dp,_,_,act⟩:=
    c30rTod5_each_same_true_degenerate_launch_shoulder_pays_the_exact_installed_cap_drift_at_its_own_receiving_chart
      τ Qe R₀ i J Γ Φ D.P up A₀ tr l η ηp gsm.continuous gp N B.log B.angle uniform
  refine ⟨d,dp,?_⟩
  intro c p φ X L A R band P W one bandIn g gp' late O dom rd label shape install kind gap clock scale low high fields rank old terminal s ss x xs hx₁ hx₂
  obtain ⟨j,o,sw,angle⟩:=
    c30rTod5_the_same_real_closed_shoulder_has_its_actual_stationary_source_and_its_unchanged_receiving_angle
      R B.log p B.angle label dom (some i) x xs hx₁ hx₂
  let a:Aw:=⟨some i,j⟩
  have lab:R.label a=some i:=congrFun label a
  obtain ⟨k,k₀,hp,hx,hy,read₀,ρ,negative⟩:=
    act c p (φ:=φ) X L A dom rd j σ σ2 invP inv comm fly event g gp' shape ori R O P s ss (bandIn ss)
      (lab.symm ▸ kind) (lab.symm ▸ gap) (lab.symm ▸ clock) (lab.symm ▸ scale) ps ws φ0 ti Pγ wrift
      (B.angleSmooth (some i) j) (B.angleInvSmooth (some i) j) (fields j)
      (rank s ss j) W (fun k y=>congrFun (congrFun (install k) s) y)
      (lab.symm ▸ low) (lab.symm ▸ high) old terminal o.1 o.2 x 0 sw (lab.symm ▸ hx₁) (lab.symm ▸ hx₂) late
  exact ⟨j,angle,negative⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_extreme_chart_installs_its_true_physical_time_minus_both_angular_velocities_on_every_closed_shoulder
