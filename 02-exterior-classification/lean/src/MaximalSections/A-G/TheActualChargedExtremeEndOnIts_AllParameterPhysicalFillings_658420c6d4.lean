import C30RTod5TheSameChargedExtremeCapConsumesItsTrueActiveLaunchAtEveryActualClosedShoulderOfItsOwnParameterFillingR6
import C30RTod5TheSameActualReceivingAngleOnItsFixedRimBookPaysAllFourInstalledRowsFromItsOwnUnitRead
import C30RSeatEndsTheSignedTangentVelocityOfTheActualChosenCapWritesInEveryTrueReceivingChartAsTheSameOrdinaryOriginalStationaryAngleDerivativeR5
import C30RSeatEndsTheSingleChosenExtremeTravelCapOwnsItsTrueUnchangedAndInstalledRayPressuresCurvaturesAndFirstJetInTheSameOriginalChargedGaussianDensityAndFlowR2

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
/-- The selected original charged cap itself, with its already measured
angular fields at one and the same sharp cap's literal receiving rows,
pays the actual phase direction at each closed installed shoulder.
The argument does not choose another old zero slice or a new cap. -/
theorem c30rTod5_the_same_charged_cap_already_in_the_actual_four_type_roster_pays_its_closed_shoulder_where_its_true_unmodified_kernel_is_used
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
    ∀(G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (tre:∀k:Idx,Ang k→ℝ×ℝ×ℝ)(X₀:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val),
    tre (some i)=tr→
    OriginalChosenExtremeCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms N Qe R₀ i D up (B.ch (some i)) J write X₀→
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun k:Idx=>k.isSome) tre
    (∀y,G'.Γ (some i) 1 y=X₀.Γ y ∧ G'.γ (some i) 1 y=X₀.γ y ∧
      G'.Yfield (some i) 1 y=X₀.Y y ∧ G'.Wfield (some i) 1 y=X₀.W y)→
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
    (∀j w,P.Γ j w=G'.capGamma B.angle j w ∧ P.γ j w=G'.capScreen B.angle j w ∧
      P.Y j w=G'.capY B.angle j w ∧ P.W j w=G'.capW B.angle j w)→
    ∀ old terminal,C30RTod5OneActualClosedShoulderPaysItsPhase N Qe (B:=B) P W old terminal (some i):=by
  classical
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=B.ch
  letI (k:I):ChartedSpace Ω ↥k.val:=B.ch (some k)
  letI:IsManifold PC ∞ ↥i.val:=model.2.1
  intro J σ G tre X₀ tt powers G' orig
  obtain ⟨im,A₀,Γ,W₀,Φ,complete,xΓ,xγ,xY,xW,_,_⟩:=powers
  obtain ⟨η,ηp,work⟩:=
    c30rTod5_the_same_actual_extreme_chart_installs_its_true_physical_time_minus_both_angular_velocities_on_every_closed_shoulder
      R₀ N Qe qa qb qψ P₀ i D up T tp per B u V n model cycles write tr lim l zero A₀ Γ W₀ Φ complete
  refine ⟨η,ηp,?_⟩
  intro c p φ X L A R band P W one bandIn g gp late O dom rd label shape installed kind gap clock scale lo hi fields
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥i.val=>D.P.eval z.1 z.2):=
    model.2.2.2.2.2.2.2.2.1
  have Winitial(y:↥i.val):mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)=W₀ y:=by
    have raw:=complete
    obtain ⟨_,_,_,_,_,_,_,_,_,init,ic,_⟩:=raw
    have v:=DFunLike.congr_fun (ic y 0).mfderiv (1:ℝ)
    change mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)=(1:ℝ) • W₀ (Φ (y,0)) at v
    rw [one_smul,init y] at v
    exact v
  apply work c p φ X L A R P W one bandIn g gp late dom rd label shape installed kind gap clock scale lo hi
  · intro j y hy a θ
    let z:=θ.symm (θ y)
    let H:Ω→L[ℝ]Ω:=mfderiv PC PC θ.symm (θ y)
    let Jθ:Ω→L[ℝ]Ω:=mfderiv PC PC θ z
    have zy:z=y:=θ.left_inv hy
    have b:=fields a (1,θ y)
    obtain ⟨dΓ,dγ,dY,dW⟩:=orig z
    have qΓ:P.Γ a (1,θ y)=G'.Γ (some i) 1 z:=b.1
    have qγ:P.γ a (1,θ y)=(G'.γ (some i) 1 z).bilinearComp H H:=b.2.1
    have qY:P.Y a (1,θ y)=Jθ (G'.Yfield (some i) 1 z):=b.2.2.1
    have qW:P.W a (1,θ y)=Jθ (G'.Wfield (some i) 1 z):=b.2.2.2
    have q₀:P.Γ a (1,θ y)=X₀.Γ y:=qΓ.trans (dΓ.trans (congrArg X₀.Γ zy))
    have q₁:P.γ a (1,θ y)=(X₀.γ y).bilinearComp H H:=
      qγ.trans (congrArg (fun K:Ω→L[ℝ]Ω→L[ℝ]ℝ=>K.bilinearComp H H)
        (dγ.trans (congrArg X₀.γ zy)))
    have q₂:P.Y a (1,θ y)=mfderiv PC PC θ y (X₀.Y y):=
      qY.trans ((congrArg (fun w:Ω=>Jθ w) dY).trans
        (congrArg (fun w:↥i.val=>mfderiv PC PC θ w (X₀.Y w)) zy))
    have q₃:P.W a (1,θ y)=mfderiv PC PC θ y (X₀.W y):=
      qW.trans ((congrArg (fun w:Ω=>Jθ w) dW).trans
        (congrArg (fun w:↥i.val=>mfderiv PC PC θ w (X₀.W w)) zy))
    refine ⟨q₀.trans (congrFun xΓ y),?_,q₂.trans ?_,q₃.trans ?_⟩
    · intro v w
      have h:=congrArg (fun K:Ω→L[ℝ]Ω→L[ℝ]ℝ=>K v w) q₁
      rw [xγ] at h
      exact h
    · exact the_true_same_cap_Y_read_in_the_actual_end_angle_is_the_signed_original_stationary_scalar_time_derivative_in_that_one_receiving_chart
        X₀ D.P σ ps xY θ (B.angleSmooth (some i) j) y hy
    · have e:X₀.W y=σ • (mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)):=
        (xW y).trans (congrArg (fun v:TangentSpace PC y=>σ • v) (Winitial y).symm)
      exact (congrArg (fun v:TangentSpace PC y=>mfderiv PC PC θ y v) e).trans (map_smul _ _ _)
  · intro s ss j β bt a γ v h U
    have exactrows:=
      c30rTod5_the_same_selected_heterogeneous_end_angle_has_all_four_rank_rows_in_its_literal_installed_book
        B G tre i j s β bt (P.Γ a) (P.γ a) (P.Y a) (P.W a) (fields a)
    let c:=tr ((B.angle (some i) j).symm β)
    let b:=tre (some i) ((B.angle (some i) j).symm β)
    have same:b=c:=congrFun tt _
    let fac(w:ℝ×ℝ×ℝ):ℝ:=actualAngularCapCanonicalFactor s (γ v v) w.1 w.2.1 w.2.2
    have f:fac b=fac c:=congrArg fac same
    change P.Γ a (s,β)=fac b*O.Γ a (1,β) ∧
      P.γ a (s,β)=fac b • c30rTod5NativeSharpEndScreen γ v (actualAngularCapJitter s) ∧
      P.Y a (s,β)=O.Y a (1,β) ∧ P.W a (s,β)=O.W a (1,β) at exactrows
    rw [f] at exactrows
    exact exactrows

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_charged_cap_already_in_the_actual_four_type_roster_pays_its_closed_shoulder_where_its_true_unmodified_kernel_is_used
