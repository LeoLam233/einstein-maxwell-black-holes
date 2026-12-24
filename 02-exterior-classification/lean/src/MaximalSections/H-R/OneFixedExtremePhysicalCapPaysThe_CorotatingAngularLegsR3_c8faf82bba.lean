import C30RTod5TheActualExtremeAnnulusPaysItsInstalledCylindricalTimeDirectionFromItsOwnStationaryProductAndOneOriginalFieldR4
import C30RTod5TheActualGeneratedCapUsesItsOwnOneDimensionalAngularPhaseForRadialTravelR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix Metric ContinuousLinearMap C30RSeatEnds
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
/-- The cap germ and the original extreme Gaussian receiving
room use the same original angle. The test on the closed physical
transition is deduced at the actual double point, including its
signed radius and its generated phase, not prescribed separately. -/
theorem c30rTod5_the_same_fixed_extreme_cap_pays_its_active_closed_switch_using_exactly_both_real_original_angular_drift_columns
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (j:Σ i,J i)[ChartedSpace Ω (Y j.1)](k:Y j.1)
    (E₀:ℝ→ℝ→Y j.1→M)(X:ℝ→E→M)(σ η l:ℝ)(ηp:0<η)(σg:σ^2=1)
    (P:StationaryFlow (Y j.1))(pC:Continuous (fun z:ℝ×Y j.1=>P.eval z.1 z.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,H.flow.eval t (E₀ r 0 y)=E₀ r (σ*t) (P.eval (σ*t) y))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=E₀ (Real.exp (-s)) 0 y)
    (xe:∀ε t r q,X ε (c30rTod5CanonicalTravelSlots.symm (t,r,q))=
      E₀ (ε*r) (t/ε) ((chartAt Ω k).symm q))
    (B:Set Ω)(BC:IsCompact B)(Bt:B⊆(chartAt Ω k).target)
    (Γ:Ω→ℝ)(γ:Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ)(W₀:Ω→Ω)
    (Γc:ContinuousOn Γ B)(γc:ContinuousOn γ B)(Γp:∀y∈B,0<Γ y)
    (γs:∀y∈B,∀u v,γ y u v=γ y v u)(γp:∀y∈B,∀u,u≠0→0<γ y u u)
    (η₀ C₀:ℝ)(hw:0<η₀)(hc:0<C₀)
    (price:∀r∈Ioo (0:ℝ) η₀,∀ε:ℝ,ε^2=1→∀a∈B,
      let z:=c30rTod5CanonicalTravelSlots.symm (0,1,a)
      let g:=restMassActualNativeSpacetimeTensorPull (X r) H.g
      let L:=c30rTod5OriginalExtremeCoframeLeg ε (W₀ a)
      dist (fun i j:Ix4=>chartB g z (L (eAxis i)) (L (eAxis j)))
        (c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ a) (γ a))≤C₀*r)
    (regular:∀r∈Ioo (0:ℝ) η₀,∀a∈B,MDifferentiableAt STModel STModel (X r)
      (c30rTod5CanonicalTravelSlots.symm (0,1,a)))
    (angle:∀y,θ j.1 j.2 y=chartAt Ω k y)
    (angleInv:∀β∈(chartAt Ω k).target,(θ j.1 j.2).symm β=(chartAt Ω k).symm β)
    (f:Ω→Ω)
    (move:∀β∈(chartAt Ω k).target,
      let a(t:ℝ×Ω):Ω:=(chartAt Ω k) (P.eval (σ*t.1) ((chartAt Ω k).symm t.2))
      HasFDerivAt a (fderiv ℝ a (0,β)) (0,β) ∧ fderiv ℝ a (0,β) (1,0)=f β):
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
      F.kind j.1=.degenerate → F.timeUnits j.1=1 → F.gapUnits j.1=g → F.scale j.1=ε →
      (∀y∈(chartAt Ω k).source,(chartAt Ω k) y∈B →
        F.Γ j (1,θ j.1 j.2 y)=Γ ((chartAt Ω k) y) ∧ F.γ j (1,θ j.1 j.2 y)=γ ((chartAt Ω k) y) ∧
        F.Y j (1,θ j.1 j.2 y)=f ((chartAt Ω k) y) ∧ F.W j (1,θ j.1 j.2 y)=σ • W₀ ((chartAt Ω k) y)) →
      ∀(old:Bool×Q)(terminal:Σ i,J i)(u:Bool×Q)(x:ActualFillingDouble d),
      (e j.1 x.val.2.val).2∈(chartAt Ω k).source →
      (chartAt Ω k) (e j.1 x.val.2.val).2∈B →
      x∈R.physicalRoom (.switch j u) →
      R.lo j.1≤d x.val.2 → d x.val.2≤R.hi j.1 →
      let y:=C.chart (.inr j) x
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-F.producesIntrinsicCaps.drift j (1,y)))
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr j) y) v v<0:=by
  obtain ⟨width,wp,call⟩:=
    c30rTod5_the_actual_charged_extreme_annulus_pays_its_true_installed_timelike_direction_with_its_same_original_roster
      N Qe e θ j k E₀ X σ η l ηp σg P pC flight event xe B BC Bt Γ γ W₀ Γc γc Γp γs γp η₀ C₀ hw hc price regular angleInv
  refine ⟨width,wp,?_⟩
  intro c p φ D L A R S₀ W F K d C ε native dom read installed g gp late ruler lo hi lab kind time gap scale fields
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
  have tag:F.kind (R.label j)=.degenerate:=by rw [lab];exact kind
  have tm:F.timeUnits (R.label j)=1:=by rw [lab];exact time
  have gg:F.gapUnits (R.label j)=g:=by rw [lab];exact gap
  have e0:F.scale (R.label j)=ε:=by rw [lab];exact scale
  have bet:β∈(chartAt Ω k).target:=Bt yB
  let move₀(t:ℝ×Ω):Ω:=(chartAt Ω k) (P.eval (σ*t.1) ((chartAt Ω k).symm t.2))
  let DP:=fderiv ℝ move₀ (0,β)
  obtain ⟨sm,gen⟩:=move β bet
  have drift:F.producesIntrinsicCaps.drift j (1,y)=
      f β+(σ*c30rTod5ActualRoundedRadiusOfExistingCap F j y) • W₀ β:=by
    change F.timeUnits (R.label j) • (match F.kind (R.label j) with
      | .asymptoticallyFlat=>(0:Ω)
      | .nondegenerate=>F.Y j (1,(L.symm y).2)
      | .degenerate=>F.Y j (1,(L.symm y).2)+
          (match F.kind (R.label j) with
          | .asymptoticallyFlat=>c30rTod5TrueOuterRadius (F.scale (R.label j))
              (3*F.scale (R.label j)-|(L.symm y).1/F.gapUnits (R.label j)|)
          | _=>c30rTod5PhysicalSignedEndRadius (F.scale (R.label j)) ((L.symm y).1/F.gapUnits (R.label j))) •
            F.W j (1,(L.symm y).2))=_
    rw [tag,tm,one_smul,y0,w0,smul_smul,mul_comm]
    simp only [c30rTod5ActualRoundedRadiusOfExistingCap,tag,β]
  have phase:DP (1,0)+(σ*c30rTod5ActualRoundedRadiusOfExistingCap F j y) • W₀ β=
      F.producesIntrinsicCaps.drift j (1,y):=by rw [gen,drift]
  exact call c p φ D L A R W F native dom read installed g gp late ruler old terminal u x q src yB
    sw readβ bb bu tag tm gg e0 g0 γ0 DP sm phase

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_fixed_extreme_cap_pays_its_active_closed_switch_using_exactly_both_real_original_angular_drift_columns
