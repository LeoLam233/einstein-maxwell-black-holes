import C30RTod5ThePureExtremeDensitiesCanBeReadDirectlyFromTheFourWrittenRankRowsInOneTrueChartR2
import C30RTod5TheSameActualReceivingAngleOnItsFixedRimBookPaysAllFourInstalledRowsFromItsOwnUnitRead

namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap ClassificationInput C30RSeatEnds WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Manifold Topology ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
local notation "E"=>SpaceTimeModel
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rTod5ExtremePowerDensitiesDirectWrittenRankOrbitChart {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod5ExtremePowerDensitiesDirectWrittenRankCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod5ExtremePowerDensitiesDirectWrittenRankCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin
local notation "Aw" => (Sigma (C30RTod5SharpRimAngle EndY))
set_option maxHeartbeats 0 in
/-- The intrinsic deformation and the installed pure cap read the
same four angular functions. Both exact cancellations are therefore
available on every actual terminal target used by the same solver. -/
theorem c30rTod5_the_same_installed_extreme_cap_pays_its_two_pure_densities_from_its_already_checked_exact_angular_rank
    [Fintype Ix](B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(i:Ix)
    (c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(φ:Idx→ℝ→ℝ)
    (X:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(band:Set ℝ)(P:C30RTod5OriginalAngularCapSeed R band)
    (cod:∀j,(A.terminal j).target=(fun z:Ici (0:ℝ)×Ω=>(z.1.val,z.2)) ⁻¹'
          (c30rTod5PhysicalRimChart B.log p B.angle j).target)
    (G:letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (trace:∀j:Idx,Ang j→ℝ×ℝ×ℝ)(s:ℝ):
    letI:=B.ch
    letI:ChartedSpace Ω ↥i.val:=B.ch (some i)
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) trace
    (∀j z,P.Γ j z=G'.capGamma B.angle j z ∧ P.γ j z=G'.capScreen B.angle j z ∧
      P.Y j z=G'.capY B.angle j z ∧ P.W j z=G'.capW B.angle j z)→
    ∀X₀:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val,
    (∀y,G.Γ (some i) 1 y=X₀.Γ y ∧ G.γ (some i) 1 y=X₀.γ y ∧
      G.Yfield (some i) 1 y=X₀.Y y ∧ G.Wfield (some i) 1 y=X₀.W y)→
    (∀y,G'.Γ (some i) 1 y=G.Γ (some i) 1 y ∧ G'.γ (some i) 1 y=G.γ (some i) 1 y ∧
      G'.Yfield (some i) 1 y=G.Yfield (some i) 1 y ∧ G'.Wfield (some i) 1 y=G.Wfield (some i) 1 y)→
    (let k:=fun y=>actualAngularCapCanonicalFactor s (X₀.γ y (X₀.Y y) (X₀.Y y))
      (trace (some i) y).1 (trace (some i) y).2.1 (trace (some i) y).2.2
     ∃Z:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val,
      (∀y,Z.Γ y=k y*X₀.Γ y ∧ Z.γ y=k y • c30rTod5NativeSharpEndScreen (X₀.γ y) (X₀.Y y) (actualAngularCapJitter s) ∧
        Z.Y y=X₀.Y y ∧ Z.W y=X₀.W y) ∧ C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation Z)→
    ∀(a:Ang (some i)),let j:Aw:=⟨some i,a⟩
      ∀z∈Prod.snd '' (A.terminal j).target,
        C30RTod5BothWrittenCapDensitiesCancelAt
          (fun y=>P.Γ j (s,y)) (fun y=>P.γ j (s,y)) (fun y=>P.Y j (s,y)) (fun y=>P.W j (s,y)) z:=by
  classical
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI:ChartedSpace Ω ↥i.val:=B.ch (some i)
  intro G' fields X₀ old unit native
  obtain ⟨Z,rows,pay⟩:=native
  intro a j z hz
  let θ:OpenPartialHomeomorph ↥i.val Ω:=B.angle (some i) a
  have tar:Prod.snd '' (A.terminal j).target⊆θ.target:=by
    rintro _ ⟨w,ws,rfl⟩
    have src: (w.1.val,w.2)∈(c30rTod5PhysicalRimChart B.log p B.angle j).target:=
      (congrArg (fun U:Set (Ici (0:ℝ)×Ω)=>w∈U) (cod j)).mp ws
    have q:(w.1.val,w.2)∈((p j.1).prod (B.angle j.1 j.2)).target:=by
      change (w.1.val,w.2)∈((B.log j.1).trans ((p j.1).prod (B.angle j.1 j.2))).target at src
      rw [OpenPartialHomeomorph.trans_target] at src
      exact src.1
    exact q.2
  refine c30rTod5_the_true_pure_cap_densities_follow_directly_from_the_written_rank_and_the_actual_original_angle
    (C:=↥i.val) θ (B.angleSmooth (some i) a) (B.angleInvSmooth (some i) a) X₀ Z (trace (some i)) s
    (fun x=>P.Γ j (1,x)) (fun x=>P.Γ j (s,x)) (fun x=>P.γ j (1,x)) (fun x=>P.γ j (s,x))
    (fun x=>P.Y j (1,x)) (fun x=>P.Y j (s,x)) (fun x=>P.W j (1,x)) (fun x=>P.W j (s,x))
    pay rows ?_ ?_ z (tar hz)
  · intro x xt
    let y:=θ.symm x
    let V:Ω→L[ℝ]Ω:=mfderiv PC PC θ.symm x
    let T:Ω→L[ℝ]Ω:=mfderiv PC PC θ y
    obtain ⟨hΓ,hγ,hY,hW⟩:=unit y
    obtain ⟨xΓ,xγ,xY,xW⟩:=old y
    obtain ⟨pΓ,pγ,pY,pW⟩:=fields j (1,x)
    have aΓ:P.Γ j (1,x)=G'.Γ (some i) 1 y:=pΓ
    have aγ:P.γ j (1,x)=(G'.γ (some i) 1 y).bilinearComp V V:=pγ
    have aY:P.Y j (1,x)=T (G'.Yfield (some i) 1 y):=pY
    have aW:P.W j (1,x)=T (G'.Wfield (some i) 1 y):=pW
    exact ⟨aΓ.trans (hΓ.trans xΓ),
      aγ.trans (congrArg (fun g:Ω→L[ℝ]Ω→L[ℝ]ℝ=>g.bilinearComp V V) (hγ.trans xγ)),
      aY.trans (congrArg T (hY.trans xY)),aW.trans (congrArg T (hW.trans xW))⟩
  · intro x xt
    exact c30rTod5_the_same_selected_heterogeneous_end_angle_has_all_four_rank_rows_in_its_literal_installed_book
      B G trace i a s x xt (P.Γ j) (P.γ j) (P.Y j) (P.W j) (fields j)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_installed_extreme_cap_pays_its_two_pure_densities_from_its_already_checked_exact_angular_rank
