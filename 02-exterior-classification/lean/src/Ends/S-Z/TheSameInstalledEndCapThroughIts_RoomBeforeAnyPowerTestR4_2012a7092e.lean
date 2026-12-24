import C30RTod5EachLiteralChosenInnerCapReadsBothOfItsTrueDensitizedAngularCancellationsThroughoutItsWholeActualInstalledTerminalTargetR4
import C30RSeatEndsTheActualThreeCanonicalPotentialTracesAndTheSamePhysicalAngularScreenProduceTheSmoothPositiveParameterizedInnerCapAndReturnTheUnchangedCapAtOneR3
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
theorem the_one_actually_installed_end_cap_reads_the_four_chosen_intrinsic_screen_and_drift_fields_on_its_entire_true_receiving_angle_source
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
      (∀i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
        G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y)→
      (∀j z,K.Γ j z=G.capGamma B.angle j z ∧ K.γ j z=G.capScreen B.angle j z ∧
        K.Y j z=G.capY B.angle j z ∧ K.W j z=G.capW B.angle j z)→

      ∀(i:I)(x y:Y i),let e:OpenPartialHomeomorph (Y i) Ω:=B.angle (some i) x;let j:Aw:=⟨some i,x⟩;y∈e.source→
      K.Γ j (1,e y)=(X i).Γ y ∧
      K.γ j (1,e y)=((X i).γ y).bilinearComp (mfderiv I₂ I₂ e.symm (e y)) (mfderiv I₂ I₂ e.symm (e y)) ∧
      K.Y j (1,e y)=mfderiv I₂ I₂ e y ((X i).Y y) ∧
      K.W j (1,e y)=mfderiv I₂ I₂ e y ((X i).W y):=by
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI(j:I):ChartedSpace Ω (Y j):=B.ch (some j)
  intro G X field install i x y e j ysrc
  let a:=e y
  let z:=e.symm a
  have ze:z=y:=e.left_inv ysrc
  let u:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e.symm a
  let v:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e z
  have h:=field i 1 z
  have ins:=install j (1,a)
  have f0 : G.capGamma B.angle j (1,a)=G.Γ (some i) 1 z := rfl
  have f1 : G.capScreen B.angle j (1,a)=(G.γ (some i) 1 z).bilinearComp u u := rfl
  have f2 : G.capY B.angle j (1,a)=v (G.Yfield (some i) 1 z) := rfl
  have f3 : G.capW B.angle j (1,a)=v (G.Wfield (some i) 1 z) := rfl
  have gv:K.Γ j (1,a)=(X i).Γ z:=(ins.1.trans f0).trans h.1
  have hv:K.γ j (1,a)=((X i).γ z).bilinearComp u u:=
    (ins.2.1.trans f1).trans (congrArg (fun g:Ω→L[ℝ]Ω→L[ℝ]ℝ=>g.bilinearComp u u) h.2.1)
  have yv:K.Y j (1,a)=v ((X i).Y z):=
    (ins.2.2.1.trans f2).trans (congrArg (fun w:Ω=>v w) h.2.2.1)
  have wv:K.W j (1,a)=v ((X i).W z):=
    (ins.2.2.2.trans f3).trans (congrArg (fun w:Ω=>v w) h.2.2.2)
  change K.Γ j (1,a)=(X i).Γ y ∧ K.γ j (1,a)=((X i).γ y).bilinearComp u u ∧
    K.Y j (1,a)=mfderiv I₂ I₂ e y ((X i).Y y) ∧ K.W j (1,a)=mfderiv I₂ I₂ e y ((X i).W y)
  exact ⟨gv.trans (congrArg ((X i).Γ) ze),hv.trans (congrArg (fun w:Y i=>((X i).γ w).bilinearComp u u) ze),
    yv.trans (congrArg (fun w:Y i=>mfderiv I₂ I₂ e w ((X i).Y w)) ze),
    wv.trans (congrArg (fun w:Y i=>mfderiv I₂ I₂ e w ((X i).W w)) ze)⟩

open C30RSeatEnds
open Tod3.StationaryRicci
theorem the_unit_canonical_parameter_leaves_the_identical_chosen_cap_gram_and_all_scalar_multipliers_untouched_at_each_actual_receiving_point
 (g:Ω→L[ℝ]Ω→L[ℝ]ℝ)(v:Ω)(a b w:ℝ):
 actualAngularCapCanonicalFactor 1 (g v v) a b w=1 ∧
 c30rTod5NativeSharpEndScreen g v (actualAngularCapJitter 1)=g:=by
 constructor
 · simp [actualAngularCapCanonicalFactor,actualAngularCapCanonicalD,actualAngularCapJitter]
 · apply ContinuousLinearMap.ext
   intro x
   apply ContinuousLinearMap.ext
   intro y
   simp [c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,actualAngularCapJitter,ContinuousLinearMap.smul_apply,smul_eq_mul]


end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_one_actually_installed_end_cap_reads_the_four_chosen_intrinsic_screen_and_drift_fields_on_its_entire_true_receiving_angle_source
#print axioms EMClassification.Tod4.the_unit_canonical_parameter_leaves_the_identical_chosen_cap_gram_and_all_scalar_multipliers_untouched_at_each_actual_receiving_point
