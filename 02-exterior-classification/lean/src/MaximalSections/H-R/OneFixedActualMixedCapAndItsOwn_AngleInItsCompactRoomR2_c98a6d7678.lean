import C30RTod5TheUniformOriginalMixedNormalAtlasPaysTheActualInstalledSwitchAlongTheSamePhysicalAngularPhaseR6
import C30RTod5TheLiteralPositiveNormalSpacetimeTransitionIsAGermOfEveryActualSignedRindlerSwitchWithItsOwnOriginalOrbitReadR2
import C30RTod5TheRawOriginalMetricOfEveryActualSignedRoomIsTheLiteralStationaryPullbackByItsOwnTrueOriginalOrbitReaderR2
import C30RTod5EachTrueSignedInnerCoordinateReadsTheLiteralOldOrbitByItsOwnUnroundedPhysicalRadiusOnItsEntireOpenGerm

import C30RTod5TheRealMixedPhysicalAnnulusPaysItsTimeOneDirectionInTheVerySameInstalledCapOnEveryLateCutR4
import C30RTod5TheActualGeneratedCapUsesItsOwnOneDimensionalAngularPhaseForRadialTravelR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds Metric
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M U I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)] {J:I→Type*}

set_option maxHeartbeats 0 in
/-- Once the real angular mark and full metric have selected their
particular Rindler cap, the genuine cutoff has a strictly timelike
time-one direction at each closed transition point of their common
compact receiving room. The point is read from that same filled
page, not prescribed as a second material mark. -/
theorem c30rTod5_the_fixed_mixed_cap_and_its_native_receiving_angle_pay_the_original_active_physical_switch
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (j:Σ i,J i){Z:Type*}[TopologicalSpace Z](mark:Y j.1≃ₜZ)
    (G:Ω×Z→M)(κ η l:ℝ)(kp:0<κ)(ηp:0<η)
    (P:StationaryFlow (Y j.1))(PC:Continuous (fun z:ℝ×Y j.1=>P.eval z.1 z.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
    (event:∀s>l,∀y:Y j.1,(N.product (0,(e j.1).symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y))
    (B:∀z:Z,OriginalCountedPhysicalRindlerPatch H G κ z)(k:Z)
    (K₀:Set (Y j.1))(KC:IsCompact K₀)(KS:K₀⊆(θ j.1 j.2).source)
    (Em:∀y∈K₀,mark y∈(B k).near)
    (dθ:∀y∈K₀,DifferentiableAt ℝ ((B (mark y)).θ∘(B k).θ.symm:Ω→Ω) ((B k).θ (mark y)))
    (pos:∀y∈K₀,∀u:Ω,u≠0→0<c30rTod5GenuineMixedLimitingAngularGram (B k).g ((B k).θ (mark y)) u u)
    (angle:∀y,θ j.1 j.2 y=(B k).θ (mark y))
    (angleInv:∀u∈(B k).θ.target,(θ j.1 j.2).symm u=mark.symm ((B k).θ.symm u))
    (f:Ω→Ω)
    (move:∀y∈K₀,
      let β:=(B k).θ (mark y)
      let b(t:ℝ×Ω):Ω:=(B k).θ (mark (P.eval t.1 (mark.symm ((B k).θ.symm t.2))))
      HasFDerivAt b (fderiv ℝ b (0,β)) (0,β) ∧ fderiv ℝ b (0,β) (1,0)=f β):
    ∃ width>0,∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)(φ:I→ℝ→ℝ)
      (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I){S₀:Set ℝ}
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
      (F:C30RTod5OriginalAngularCapSeed R S₀),
      let K:=c30rTod5SameOriginalCut e c
      let d:=D.radius∘(Subtype.val:K→Q)
      let C:=A.closedWrittenDoubleCover.repackNative L
      let ε:=c30rTod5OriginalRatioScale false (c j.1)
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source) →
      (∀j q,q∈(A.terminal j).source → ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val) →
      (∀j,W.model j=F.producesIntrinsicCaps.writtenModel j) →
      ∀g:ℝ,0<g → ε<width → (∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1)))) →
      R.lo j.1=g*(ε/4) → R.hi j.1=g*(3*ε/4) → R.label j=j.1 →
      F.kind j.1=.nondegenerate → F.κ j.1=κ → F.timeUnits j.1=1 → F.gapUnits j.1=g → F.scale j.1=ε →
      (∀y∈K₀,F.Γ j (1,θ j.1 j.2 y)=1 ∧
        F.γ j (1,θ j.1 j.2 y)=c30rTod5GenuineMixedLimitingAngularGram (B k).g (θ j.1 j.2 y) ∧
        F.Y j (1,θ j.1 j.2 y)=f (θ j.1 j.2 y) ∧ F.W j (1,θ j.1 j.2 y)=0) →
      ∀(old:Bool×Q)(terminal:Σ i,J i)(u:Bool×Q)(x:ActualFillingDouble d),
      (e j.1 x.val.2.val).2∈K₀ → x∈R.physicalRoom (.switch j u) →
      R.lo j.1≤d x.val.2 → d x.val.2≤R.hi j.1 →
      let y:=C.chart (.inr j) x
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-F.producesIntrinsicCaps.drift j (1,y)))
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr j) y) v v<0:=by
  let S:=mark '' K₀
  have SC:IsCompact S:=KC.image mark.continuous
  have incl:S⊆(B k).near:=by rintro _ ⟨y,h,rfl⟩;exact Em y h
  have changeSmooth:∀q∈S,DifferentiableAt ℝ ((B q).θ∘(B k).θ.symm:Ω→Ω) ((B k).θ q):=by
    rintro _ ⟨y,h,rfl⟩;exact dθ y h
  have positive:∀q∈S,∀v:Ω,v≠0→0<c30rTod5GenuineMixedLimitingAngularGram (B k).g ((B k).θ q) v v:=by
    rintro _ ⟨y,h,rfl⟩;exact pos y h
  obtain ⟨width,wp,call⟩:=c30rTod5_the_actual_mixed_physical_annulus_supplies_the_own_installed_timelike_phase_on_every_late_signed_copy
    N Qe e θ j mark G κ η l kp ηp P PC flight event B k S SC incl changeSmooth positive angleInv
  refine ⟨width,wp,?_⟩
  intro c p φ D L A R Ba W F K d C ε dom read installed g gp late ruler lo hi lab kind gravity time gap scale fields
    old terminal u x own sw low high y v
  let b:ℝ:=(L.symm y).1
  let a:Y j.1:=(e j.1 x.val.2.val).2
  let β:Ω:=(B k).θ (mark a)
  have xs:x∈(C.chart (.inr j)).source:=(W.physicalRoomBook old terminal).physicalFilling.atHome (.switch j u) sw
  have xt:y∈(C.chart (.inr j)).target:=(C.chart (.inr j)).map_source xs
  have xA:x.val.2∈(A.terminal j).source:=by
    change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr j)).source at xs
    rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inr j)] at xs
    exact xs
  have xy:L.symm y=(x.val.1,(A.terminal j x.val.2).2):=by
    change L.symm (L (A.writtenDoubleChart (.inr j) x))=_
    rw [L.symm_apply_apply]
    rfl
  have ab:|b|=d x.val.2:=by
    change |(L.symm y).1|=_
    rw [xy]
    exact actualFillingDouble_abs_coordinate d A.dnonneg x
  have bb:g*(ε/4)≤|b|:=by rw [ab,←lo];exact low
  have bu:|b|≤g*(3*ε/4):=by rw [ab,←hi];exact high
  have readβ:(L.symm y).2=β:=by
    rw [xy]
    exact (congrArg Prod.snd (read j _ xA)).trans (angle a)
  have readθ:θ j.1 j.2 a=(L.symm y).2:=(angle a).trans readβ.symm
  obtain ⟨g0,γ,y0,w0⟩:=fields a own
  rw [readθ] at g0 γ y0 w0
  let angleFlow(t:ℝ×Ω):Ω:=(B k).θ (mark (P.eval t.1 (mark.symm ((B k).θ.symm t.2))))
  let DP:=fderiv ℝ angleFlow (0,β)
  obtain ⟨df,gen⟩:=move a own
  have gen':DP (1,0)=f (L.symm y).2:=gen.trans (congrArg f readβ.symm)
  have tag:F.kind (R.label j)=.nondegenerate:=by rw [lab];exact kind
  have tm:F.timeUnits (R.label j)=1:=by rw [lab];exact time
  have gg:F.gapUnits (R.label j)=g:=by rw [lab];exact gap
  have e0:F.scale (R.label j)=ε:=by rw [lab];exact scale
  have kap:F.κ (R.label j)=κ:=by rw [lab];exact gravity
  have modelPhase:=F.the_generated_model_pays_its_exact_corotating_clock_and_two_radial_directions j 1 W.one y xt
    (f (L.symm y).2) 1 0 (by simpa only [one_smul] using y0) (by simpa only [zero_smul] using w0)
  have drift:F.producesIntrinsicCaps.drift j (1,y)=f (L.symm y).2:=by
    simpa only [c30rTod5TrueCapPhaseSpeed,tag,tm,one_mul,one_smul] using modelPhase.1
  exact call c p φ D L A R W F W.native dom read installed g gp late ruler old terminal u x (mark a)
    ⟨a,own,rfl⟩ sw readβ bb bu tag kap tm gg e0 g0 (γ.trans (congrArg (c30rTod5GenuineMixedLimitingAngularGram (B k).g) readβ)) DP df (gen'.trans drift.symm)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_mixed_cap_and_its_native_receiving_angle_pay_the_original_active_physical_switch
