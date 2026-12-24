import C30RTod5TheActualOrdinaryPositiveAnnulusPaysTheInstalledOriginalTimeDirectionUsingOnlyItsOwnTrueGaussianClockR2
import C30RTod5TheActualGeneratedCapUsesItsOwnOneDimensionalAngularPhaseForRadialTravelR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix Metric ContinuousLinearMap C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M U I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)] {J:I→Type*}

set_option maxHeartbeats 0 in
/-- The cap germ and the original ordinary Gaussian receiving
room use the same original angle. The test on the closed physical
transition is deduced at the actual double point, including its
signed radius and its generated phase, not prescribed separately. -/
theorem c30rTod5_the_same_fixed_ordinary_positive_cap_pays_the_full_active_switch_on_one_original_angle_neighborhood
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (j:Σ i,J i)[ChartedSpace Ω (Y j.1)](k:Y j.1)
    (J₀:ℝ→ℝ×Y j.1→M)(κ T ret σ δ η l:ℝ)(kp:0<κ)(tp:0<T)(dp:0<δ)(ηp:0<η)(σg:σ^2=1)
    (P:StationaryFlow (Y j.1))(pC:Continuous (fun z:ℝ×Y j.1=>P.eval z.1 z.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀p:ℝ×Y j.1,∀t:ℝ,
      H.flow.eval t (J₀ r p)=J₀ r (p.1+σ*t,P.eval (σ*t) p.2))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=
      J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
    (O:Set Ω)(Oo:IsOpen O)(center:(chartAt Ω k) k∈O)(ot:O⊆(chartAt Ω k).target)
    (X:ℝ×ℝ×Ω→M)(xe:∀v,X v=J₀ v.1 (v.2.1,(chartAt Ω k).symm v.2.2))
    (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T ret δ O)
    (γ:Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ)(γc:ContinuousOn γ O)
    (γs:∀y∈O,∀a b,γ y a b=γ y b a)(γp:∀y∈O,∀a,a≠0→0<γ y a a)
    (screen:∀z:E,axisRead 1 z∈Ioo (0:ℝ) δ → (actualSingleNullCollarRead z).2.2∈O →
      let f:=restMassActualNativeSpacetimeTensorPull (X∘actualSingleNullCollarRead) H.g (gncActualRadialFoot z)
      positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3)=
      c30rTod5NormalizedMixedRindlerFourMatrix κ (γ (actualSingleNullCollarRead z).2.2))
    (angle:∀y,θ j.1 j.2 y=chartAt Ω k y)
    (angleInv:∀β∈(chartAt Ω k).target,(θ j.1 j.2).symm β=(chartAt Ω k).symm β)
    (f:Ω→Ω)
    (move:∀β∈(chartAt Ω k).target,
      let a(t:ℝ×Ω):Ω:=(chartAt Ω k) (P.eval (σ*t.1) ((chartAt Ω k).symm t.2))
      HasFDerivAt a (fderiv ℝ a (0,β)) (0,β) ∧ fderiv ℝ a (0,β) (1,0)=f β):
    ∃(b:ℝ),0<b ∧ ball ((chartAt Ω k) k) b⊆O ∧
    ∃width>0,∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)(φ:I→ℝ→ℝ)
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
      (letI:=H.actualOrbitChartedSpace;∀ z q,q∈(A.core z).source →
        q.val∈(extChartAt CutModel z).source ∧ L (A.core z q)=(extChartAt CutModel z) q.val) →
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source) →
      (∀j q,q∈(A.terminal j).source → ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val) →
      (∀j,W.model j=F.producesIntrinsicCaps.writtenModel j) →
      ∀g:ℝ,0<g → ε<width → (∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1)))) →
      R.lo j.1=g*(ε/4) → R.hi j.1=g*(3*ε/4) → R.label j=j.1 →
      F.kind j.1=.nondegenerate → F.κ j.1=κ → F.timeUnits j.1=1 → F.gapUnits j.1=g → F.scale j.1=ε →
      (∀y∈(chartAt Ω k).source,(chartAt Ω k) y∈ball ((chartAt Ω k) k) b →
        F.Γ j (1,θ j.1 j.2 y)=1 ∧ F.γ j (1,θ j.1 j.2 y)=γ ((chartAt Ω k) y) ∧
        F.Y j (1,θ j.1 j.2 y)=f ((chartAt Ω k) y) ∧ F.W j (1,θ j.1 j.2 y)=0) →
      ∀(old:Bool×Q)(terminal:Σ i,J i)(u:Bool×Q)(x:ActualFillingDouble d),
      (e j.1 x.val.2.val).2∈(chartAt Ω k).source →
      (chartAt Ω k) (e j.1 x.val.2.val).2∈ball ((chartAt Ω k) k) b →
      x∈R.physicalRoom (.switch j u) →
      R.lo j.1≤d x.val.2 → d x.val.2≤R.hi j.1 →
      let y:=C.chart (.inr j) x
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-F.producesIntrinsicCaps.drift j (1,y)))
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr j) y) v v<0:=by
  obtain ⟨d₀,d₀p,width,wp,call⟩:=
    c30rTod5_the_actual_ordinary_positive_physical_annulus_pays_its_same_installed_timelike_direction
      N Qe e θ j k J₀ κ T ret σ δ η l kp tp dp ηp σg P pC flight event
      O Oo center ot X xe field γ γc γs γp screen angleInv
  obtain ⟨a,ap,aO⟩:=Metric.isOpen_iff.mp Oo _ center
  let b:=min a d₀
  have bp:0<b:=lt_min ap d₀p
  have bO:ball ((chartAt Ω k) k) b⊆O:=(Metric.ball_subset_ball (min_le_left _ _)).trans aO
  refine ⟨b,bp,bO,width,wp,?_⟩
  intro c p φ D L A R S₀ W F K d C ε native dom read installed g gp late ruler lo hi lab kind gravity time gap scale fields
    old terminal u x src yB sw low high y v
  let q:Y j.1:=(e j.1 x.val.2.val).2
  let β:Ω:=chartAt Ω k q
  let t:ℝ:=(L.symm y).1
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
  have ab:|t|=d x.val.2:=by
    change |(L.symm y).1|=_
    rw [xy]
    exact actualFillingDouble_abs_coordinate d A.dnonneg x
  have bb:g*(ε/4)≤|t|:=by rw [ab,←lo];exact low
  have bu:|t|≤g*(3*ε/4):=by rw [ab,←hi];exact high
  have readβ:(L.symm y).2=β:=by
    rw [xy]
    exact (congrArg Prod.snd (read j _ xA)).trans (angle q)
  have readθ:θ j.1 j.2 q=(L.symm y).2:=(angle q).trans readβ.symm
  obtain ⟨g0,γ0,y0,w0⟩:=fields q src yB
  rw [readθ] at g0 γ0 y0 w0
  have tag:F.kind (R.label j)=.nondegenerate:=by rw [lab];exact kind
  have tm:F.timeUnits (R.label j)=1:=by rw [lab];exact time
  have gg:F.gapUnits (R.label j)=g:=by rw [lab];exact gap
  have e0:F.scale (R.label j)=ε:=by rw [lab];exact scale
  have kap:F.κ (R.label j)=κ:=by rw [lab];exact gravity
  have bet:β∈(chartAt Ω k).target:=ot (bO yB)
  let move₀(t:ℝ×Ω):Ω:=(chartAt Ω k) (P.eval (σ*t.1) ((chartAt Ω k).symm t.2))
  let DP:=fderiv ℝ move₀ (0,β)
  obtain ⟨sm,gen⟩:=move β bet
  have modelPhase:=F.the_generated_model_pays_its_exact_corotating_clock_and_two_radial_directions j 1 W.one y xt
    (f β) 1 0 (by simpa only [one_smul] using y0) (by simpa only [zero_smul] using w0)
  have drift:F.producesIntrinsicCaps.drift j (1,y)=f β:=by
    simpa only [c30rTod5TrueCapPhaseSpeed,tag,tm,one_mul,one_smul] using modelPhase.1
  exact call c p φ D L A R W F native dom read installed g gp late ruler old terminal u x q src
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) yB))
    sw readβ bb bu tag kap tm gg e0 g0 γ0 DP sm (gen.trans drift.symm)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_fixed_ordinary_positive_cap_pays_the_full_active_switch_on_one_original_angle_neighborhood
