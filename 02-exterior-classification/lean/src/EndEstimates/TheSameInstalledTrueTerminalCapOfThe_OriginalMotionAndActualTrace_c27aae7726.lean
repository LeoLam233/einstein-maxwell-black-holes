import C30RTod6TheActualHeterogeneousCanonicalCapTensorReadsItsExactRankChangeAndBothRequiredAngularPowerCancellationsFromOnlyItsOriginalMeasuredAngularMotion
import C30RTod6TheOneMeasuredIntrinsicAngularActionAndItsThreeActualInvariantTracesProduceTheWholeTrueJointFlowGermInEachOriginalFiniteCapReception
import C30RTod5TheTrueCutTerminalAngleTargetSitsInItsSameOriginalReceivingChartWithoutAnySmoothnessOrOtherChoice
import C30RTod5EachLiteralChosenInnerCapReadsBothOfItsTrueDensitizedAngularCancellationsThroughoutItsWholeActualInstalledTerminalTargetR4
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix C30RSeatEnds
open Tod3.SpinClifford Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => ℝ×ℝ
local notation "I₂" => 𝓘(ℝ,Ω)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}
variable {I:Type*}[Fintype I] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Idx" => Option I
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "Q" => C30RBase H


theorem c30rTod6_the_same_installed_angular_model_at_every_physical_positive_sharp_parameter_pays_both_power_equations_in_its_own_true_terminal_domain
    [ChartedSpace SpaceModel (OrbitSpace H.flow H.outside)]
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
    (d:c30rTod5SameOriginalCut B.log c→ℝ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts d Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx){band:Set ℝ}
    (K:C30RTod5OriginalAngularCapSeed R band)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
    (rd:∀j q,q∈(A.terminal j).source→
      ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val):
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
    letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
    ∀(G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ)(i:I)(im:IsManifold I₂ ∞ (Y i))
      (X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(P:StationaryFlow (Y i))(a:ℝ),
      (∀y,G.Γ (some i) 1 y=X.Γ y ∧ G.γ (some i) 1 y=X.γ y ∧ G.Yfield (some i) 1 y=X.Y y)→
      ContMDiff (RModel.prod I₂) I₂ ∞ (fun w:ℝ×Y i=>P.eval w.1 w.2)→
      C30RTod5CapActionPreservesItsLiteralShape X P→
      (∀y,X.Y y=a • mfderiv RModel I₂ (fun t:ℝ=>P.eval t y) 0 (1:ℝ))→
      (∀t y,trace (some i) (P.eval t y)=trace (some i) y)→
      ∀(s:ℝ),s∈Icc (0:ℝ) 1→∀(x:Y i)(β:Ω),β∈Prod.snd '' (A.terminal ⟨some i,x⟩).target→
      let j:Aw:=⟨some i,x⟩
      let e:=B.angle (some i) x
      let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun v:Idx=>v.isSome) trace
      ContDiffOn ℝ ∞ (fun y:Ω=>trace (some i) (e.symm y)) e.target→
      (∀y∈e.target,K.Γ j (s,y)=G'.capGamma B.angle j (s,y) ∧
        K.γ j (s,y)=G'.capScreen B.angle j (s,y) ∧ K.Y j (s,y)=G'.capY B.angle j (s,y))→
      let Γ:=fun y:Ω=>K.Γ j (s,y)
      let γ:=c30rTod5WrittenSymmetricPlaneGram (fun y:Ω=>K.γ j (s,y))
      let Y':=fun y:Ω=>K.Y j (s,y)
      0<Γ β ∧ 0<(γ β).det ∧ DifferentiableAt ℝ Γ β ∧
      DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) β ∧ DifferentiableAt ℝ Y' β ∧
      fderiv ℝ Γ β (Y' β)=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y' y) β=0:=by
  classical
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  intro G trace i im X P a exactField ps keep gen fixed s hs x β tgt j eGiven G' trS receive Γ γ Y'
  letI instYC : ChartedSpace Ω (Y i) := B.ch (some i)
  let e : OpenPartialHomeomorph (Y i) Ω := B.angle (some i) x
  letI:IsManifold I₂ ∞ (Y i):=im
  have es:ContMDiffOn I₂ I₂ ∞ e e.source:=B.angleSmooth (some i) x
  have ei:ContMDiffOn I₂ I₂ ∞ e.symm e.target:=B.angleInvSmooth (some i) x
  have bt:β∈e.target:=c30rTod5_the_actual_inner_terminal_target_reads_only_the_same_original_receiving_angles
    B.log c p B.angle d A dom rd j tgt
  let F:=fun w:ℝ×Ω=>e (P.eval (a*w.1) (e.symm w.2))
  let g₀:=fun y:Ω=>G.capGamma B.angle j (1,y)
  let h₀:=fun y:Ω=>G.capScreen B.angle j (1,y)
  let V₀:=fun y:Ω=>G.capY B.angle j (1,y)
  have GE:g₀=X.Γ∘e.symm:=by funext q;exact (exactField (e.symm q)).1
  have AE:h₀=c30rTod5LiteralAngularGramWrittenIn X.γ e:=by
    funext q
    let S:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e.symm q
    have hs₀ : G.capScreen B.angle j (1,q) = (G.γ (some i) 1 (e.symm q)).bilinearComp S S := rfl
    exact hs₀.trans (congrArg (fun b:Ω→L[ℝ]Ω→L[ℝ]ℝ=>b.bilinearComp S S) (exactField (e.symm q)).2.1)
  have VE:V₀=(fun q:Ω=>mfderiv I₂ I₂ e (e.symm q) (X.Y (e.symm q))):=by
    funext q
    let D : Ω→L[ℝ]Ω := mfderiv I₂ I₂ e (e.symm q)
    have hv₀ : G.capY B.angle j (1,q) = D (G.Yfield (some i) 1 (e.symm q)) := rfl
    exact hv₀.trans (congrArg (fun v:Ω=>D v) (exactField (e.symm q)).2.2)
  obtain ⟨r,rp,sub,Fs,ΓS,γS,positive,zero,group,iso,flow⟩:=
    c30rTod6_the_one_actual_intrinsic_end_motion_produces_the_joint_original_chart_germ_its_true_group_velocity_and_all_three_invariant_measured_traces
      X P a ps keep gen (trace (some i)) fixed e es ei β bt
  let O:=Metric.ball β r
  have center:β∈O:=Metric.mem_ball_self rp
  let trueΓ:=fun y:Ω=>G'.capGamma B.angle j (s,y)
  let trueγ:=c30rTod5WrittenSymmetricPlaneGram (fun y:Ω=>G'.capScreen B.angle j (s,y))
  let trueY:=fun y:Ω=>G'.capY B.angle j (s,y)
  have proj:0<trueΓ β ∧ 0<(trueγ β).det ∧ DifferentiableAt ℝ trueΓ β ∧
      DifferentiableAt ℝ (fun y=>Real.sqrt (trueγ y).det) β ∧ DifferentiableAt ℝ trueY β ∧
      fderiv ℝ trueΓ β (trueY β)=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (trueγ y).det • trueY y) β=0:=by
    apply c30rTod6_the_measured_original_angular_isometry_and_its_three_physical_potential_traces_give_the_cancellations_of_that_same_actual_deformed_cap_book
      G (fun v:Idx=>v.isSome) trace B.angle j (by rfl) B.angleSmooth B.angleInvSmooth O Metric.isOpen_ball sub β center r rp s hs F Fs
    · change ContDiffOn ℝ ∞ g₀ O;rw [GE];exact ΓS
    · change ContDiffOn ℝ ∞ h₀ O;rw [AE];exact γS
    · exact trS.mono sub
    · intro q h
      change 0<g₀ q ∧ (∀v w,h₀ q v w=h₀ q w v) ∧ ∀v,v≠0→0<h₀ q v v
      rw [GE,AE]
      exact positive q h
    · exact zero
    · exact group
    · change ∀ᶠ t:ℝ in 𝓝 0,(∀v w:Ω,h₀ (F (t,β)) (fderiv ℝ F (t,β) (0,v)) (fderiv ℝ F (t,β) (0,w))=h₀ β v w) ∧
           g₀ (F (t,β))=g₀ β ∧ trace (some i) (e.symm (F (t,β)))=trace (some i) (e.symm β)
      rw [GE,AE];exact iso
    · intro q h
      change V₀ q=c30rTod5NativeWrittenAngularVelocity F q
      rw [VE];exact flow q h
  obtain ⟨pos,det,df,da,dy,fx,dv⟩:=proj
  have near:=e.open_target.eventually_mem bt
  have gr:Γ=ᶠ[𝓝 β]trueΓ:=near.mono (fun y h=>(receive y h).1)
  have rot:Y'=ᶠ[𝓝 β]trueY:=near.mono (fun y h=>(receive y h).2.2)
  have scr:γ=ᶠ[𝓝 β]trueγ:=by
    filter_upwards [near] with y h
    dsimp only [γ,trueγ,c30rTod5WrittenSymmetricPlaneGram]
    rw [(receive y h).2.1]
  have area:(fun y=>Real.sqrt (γ y).det)=ᶠ[𝓝 β](fun y=>Real.sqrt (trueγ y).det):=scr.mono
    (fun _ h=>congrArg (fun v:Matrix (Fin 2) (Fin 2) ℝ=>Real.sqrt v.det) h)
  refine ⟨gr.self_of_nhds.symm ▸ pos,scr.self_of_nhds.symm ▸ det,df.congr_of_eventuallyEq gr,
          da.congr_of_eventuallyEq area,dy.congr_of_eventuallyEq rot,?_,?_⟩
  · rw [gr.fderiv_eq,rot.self_of_nhds];exact fx
  · have vr:(fun y=>Real.sqrt (γ y).det • Y' y)=ᶠ[𝓝 β](fun y=>Real.sqrt (trueγ y).det • trueY y):=by
      filter_upwards [area,rot] with y hm hr
      change Real.sqrt (γ y).det • Y' y=Real.sqrt (trueγ y).det • trueY y
      rw [hm,hr]
    unfold c30rTod5ActualPlaneVectorDivergence at dv ⊢
    rw [vr.fderiv_eq];exact dv
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_installed_angular_model_at_every_physical_positive_sharp_parameter_pays_both_power_equations_in_its_own_true_terminal_domain
