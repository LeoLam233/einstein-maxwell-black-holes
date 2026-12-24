import C30RTod5TheTrueCutTerminalAngleTargetSitsInItsSameOriginalReceivingChartWithoutAnySmoothnessOrOtherChoice
import C30RTod5ThePhysicalAngularCancellationOfTheActuallyChosenCapIsKeptExactlyInItsInstalledNativeTensorAndDriftRows
import C30RTod5TheActualOldMaximalSolutionKeepsTheSamePhysicalEndRadiusCapAndSwitchOnEveryLateOriginalDoubleR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.SpinClifford Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "Ω" => ℝ×ℝ
local notation "I₂" => 𝓘(ℝ,Ω)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}
variable {I:Type*}[Finite I] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Idx" => Option I
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
theorem c30rTod5_the_same_native_terminal_angular_target_pays_both_actual_installed_cap_divergences_without_an_overlap_assumption
    [ChartedSpace SpaceModel (OrbitSpace H.flow H.outside)]
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
    (d:c30rTod5SameOriginalCut B.log c→ℝ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts d Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (K:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
    (rd:∀j q,q∈(A.terminal j).source→
      ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val):
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
    letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
    ∀(G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i)),
      (∀i:I,C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation (X i))→
      (∀i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
        G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y)→
      (∀j z,K.Γ j z=G.capGamma B.angle j z ∧ K.γ j z=G.capScreen B.angle j z ∧
        K.Y j z=G.capY B.angle j z ∧ K.W j z=G.capW B.angle j z)→
      ∀(i:I)(x:Y i)(β:Ω),β∈Prod.snd '' (A.terminal ⟨some i,x⟩).target→
      let j:Aw:=⟨some i,x⟩
      let Γ:=fun y:Ω=>K.Γ j (1,y)
      let γ:=c30rTod5WrittenSymmetricPlaneGram (fun y:Ω=>K.γ j (1,y))
      let P:=fun y:Ω=>K.Y j (1,y)
      let W:=fun y:Ω=>K.W j (1,y)
      0<Γ β ∧ 0<(γ β).det ∧ DifferentiableAt ℝ Γ β ∧
      DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) β ∧
      DifferentiableAt ℝ W β ∧ DifferentiableAt ℝ P β ∧
      fderiv ℝ Γ β (W β)=0 ∧ fderiv ℝ Γ β (P β)=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • W y) β=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • P y) β=0:=by
  classical
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  intro G X hc exactField installed i x β tgt j Γ γ P W
  let e:OpenPartialHomeomorph (Y i) Ω:=B.angle (some i) x
  have bT:β∈e.target:=
    c30rTod5_the_actual_inner_terminal_target_reads_only_the_same_original_receiving_angles
      B.log c p B.angle d A dom rd j tgt
  let A₁:=fun y:Ω=>K.γ j (1,y)
  let U(y:Ω):Y i:=e.symm y
  let T(y:Ω):Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e (U y)
  let S(y:Ω):Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e.symm y
  have GE:Γ=(X i).Γ ∘ e.symm:=by
    funext y
    have f:(G.capGamma B.angle j (1,y))=G.Γ (some i) 1 (U y):=rfl
    exact ((installed j (1,y)).1.trans f).trans (exactField i 1 (U y)).1
  have AE:A₁=c30rTod5LiteralAngularGramWrittenIn (X i).γ e:=by
    funext y
    have f:(G.capScreen B.angle j (1,y))=(G.γ (some i) 1 (U y)).bilinearComp (S y) (S y):=rfl
    have c:=congrArg (fun B₀:Ω→L[ℝ]Ω→L[ℝ]ℝ=>B₀.bilinearComp (S y) (S y)) (exactField i 1 (U y)).2.1
    exact ((installed j (1,y)).2.1.trans f).trans c
  have PE:P=(fun y:Ω=>mfderiv I₂ I₂ e (e.symm y) ((X i).Y (e.symm y))) :=by
    funext y
    have f:(G.capY B.angle j (1,y))=T y (G.Yfield (some i) 1 (U y)):=rfl
    exact ((installed j (1,y)).2.2.1.trans f).trans
      (congrArg (fun v:Ω=>T y v) (exactField i 1 (U y)).2.2.1)
  have WE:W=(fun y:Ω=>mfderiv I₂ I₂ e (e.symm y) ((X i).W (e.symm y))) :=by
    funext y
    have f:(G.capW B.angle j (1,y))=T y (G.Wfield (some i) 1 (U y)):=rfl
    exact ((installed j (1,y)).2.2.2.trans f).trans
      (congrArg (fun v:Ω=>T y v) (exactField i 1 (U y)).2.2.2)
  exact c30rTod5_the_two_intrinsic_cancellation_laws_pass_to_the_four_exact_installed_angular_rows
    (X i) (hc i) e (B.angleSmooth (some i) x) (B.angleInvSmooth (some i) x)
    Γ A₁ P W β bT GE.eventuallyEq AE.eventuallyEq PE.eventuallyEq WE.eventuallyEq
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_terminal_angular_target_pays_both_actual_installed_cap_divergences_without_an_overlap_assumption
