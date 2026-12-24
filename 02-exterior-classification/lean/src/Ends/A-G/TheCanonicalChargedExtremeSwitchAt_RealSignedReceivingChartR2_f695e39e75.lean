import C30RSeatEndsEachGenuineExtremeRimOfTheActualCofinalPhysicalDoubleSuppliesItsPreciseInstalledRawAndCanonicallyDeformedCapGermsAndCutoffIncludingBothEndsOfItsClosedRatioBandR3
import C30RSeatEndsTheActualInstalledADMSwitchOfTheChargedExtremeEndHasOneUniformPhysicalFirstJetErrorOnEveryCofinalSignedCutFromItsGenuineAnnularWordsAndTheSameRatioModel
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M U I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
 {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}


/-- The raw reader is the genuine old-home pullback on the original physical
overlap.  The cap reader is the installed nonlinear parameter-dependent seed,
not a formal interchange of the two sides. The matching identities hold on
open spacetime germs even at the endpoints of the closed transition band. -/
theorem the_full_first_jet_of_the_actual_installed_extreme_switch_on_both_pages_of_its_closed_ratio_cut_is_exactly_the_genuine_nonlinear_ADM_interpolation_of_its_original_physical_field_and_its_parameterized_canonical_cap
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q₀:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i))(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
    (θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,J i) Ω)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (j:Σ i,J i)[ChartedSpace Ω (Y j.1)][IsManifold PC ∞ (Y j.1)](k:Y j.1)
    (V:ℝ→ℝ×Y j.1→M)(Γ:Y j.1→ℝ)(Φ:Y j.1×ℝ→Y j.1)(P:StationaryFlow (Y j.1))
    (σ l η:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×Y j.1,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (g:ℝ)(gp:0<g)(shape:∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1))))

    (side:ℝ)(ss:side^2=1)(up:Bool)(orient:∀t,orientedStationaryTime up t=σ*t)
    (R:C30RTod5ActualSameTruncationShellRoster A L I){Spar:Set ℝ}
    (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar)
    (A₀:(i:Y j.1)→OriginalNativeChargedHorizonRoom H V i)(tr:Y j.1→ℝ×ℝ×ℝ)(s:ℝ)(sS:s∈Spar)
    (kind:F.kind (R.label j)=.degenerate)(gunit:F.gapUnits (R.label j)=g)(tunit:F.timeUnits (R.label j)=1)
    (scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
    (flow:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×Y j.1=>P.eval t.1 t.2))
    (smoothW:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×Y j.1=>Φ (t.2,t.1)))(W₀:∀x,Φ (x,0)=x)
    (gs:Continuous Γ)(ti:∀t x,tr (P.eval t x)=tr x)
    (iso:∀t x u v,actualOriginalChargedTangentGram A₀ (P.eval t x)
        (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=actualOriginalChargedTangentGram A₀ x u v)
    (wr:∀x∈(chartAt Ω k).source,(chartAt Ω k) x∈Metric.ball (chartAt Ω k k) (A₀ k).d→
        mfderiv PC PC (chartAt Ω k) x (mfderiv RModel PC (fun t:ℝ=>Φ (x,t)) 0 (1:ℝ))=
        chargedNativePhysicalDriftVector (A₀ k).A (Γ∘(chartAt Ω k).symm) ((chartAt Ω k) x))
    (forward:ContMDiffOn PC PC ∞ (θ j.1 j.2) (θ j.1 j.2).source)
    (back:ContMDiffOn PC PC ∞ (θ j.1 j.2).symm (θ j.1 j.2).target)
  (original:∀y∈(θ j.1 j.2).source,
    O.Γ j (1,(θ j.1 j.2) y)=Γ y ∧
    (∀v w:Ω,O.γ j (1,(θ j.1 j.2) y) v w=actualOriginalChargedTangentGram A₀ y
      (mfderiv PC PC (θ j.1 j.2).symm ((θ j.1 j.2) y) v) (mfderiv PC PC (θ j.1 j.2).symm ((θ j.1 j.2) y) w)) ∧
    O.Y j (1,(θ j.1 j.2) y)=σ • deriv (fun t:ℝ=>(θ j.1 j.2) (P.eval t y)) 0 ∧
    O.W j (1,(θ j.1 j.2) y)=σ • mfderiv PC PC (θ j.1 j.2) y (mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)))
  (parameter:∀η:Ω,
    let g:=O.γ j (1,η)
    let v:=O.Y j (1,η)
    let u:=tr ((θ j.1 j.2).symm η)
    let h:=actualAngularCapCanonicalFactor s (g v v) u.1 u.2.1 u.2.2
    F.Γ j (s,η)=h*O.Γ j (1,η) ∧ F.γ j (s,η)=h • c30rTod5NativeSharpEndScreen g v (actualAngularCapJitter s) ∧
    F.Y j (s,η)=O.Y j (1,η) ∧ F.W j (s,η)=O.W j (1,η))

    (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q₀ A L R Spar)
    (installed:∀q x,book.model q s x=F.producesIntrinsicCaps.writtenModel q s x)
    (first:R.lo (R.label j)=g*c30rTod5OriginalRatioScale false (c j.1)/4)
    (last:R.hi (R.label j)=3*g*c30rTod5OriginalRatioScale false (c j.1)/4)
    (b:Bool)(p₀:C30RBase H)(z:E):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    let E₀:=chartAt Ω k
    let a:=c30rTod5CanonicalTravelSlots
    let β:=fun w:E=>(a w).2.2
    let r:=fun w:E=>(a w).2.1
    let y:=fun w:E=>P.eval (-(a w).1/ε) (E₀.symm (β w))
    let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P (θ j.1 j.2) k
    let Z:=fun w:E=>(actualAxisRepack (h w)).2
    let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
    let B:=book.physicalRoomBook (b,p₀) j
    let W:=B.physicalFilling
    let location:C30RTod5ActualFillRoomIndex (C30RBase H) (Σi,J i):=.switch j (b,p₀)
    let pts:=fun w:E=>(C.chart (.inr j)).symm (Z w)
    let Jac:=actualChartJacobian h
    let pos:=fun w:E=>C.chart (W.home location) (pts w)
    let pull:=fun (U:SpaceModel→Matrix Ix4 Ix4 ℝ) (w:E)=>(Jac w).transpose * U (pos w) * Jac w
    0<ε→β z∈Metric.ball (E₀ k) (A₀ k).d→y z∈(θ j.1 j.2).source→
    Z z∈(C.chart (.inr j)).target→pts z∈W.room location→
    (r z∈Icc (1/2:ℝ) 1)→l < -Real.log (ε*r z)→Γ (y z)*(ε*r z)∈Ioo (0:ℝ) η→
    let raw:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s)
    let model:=originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s
    let live:=pull (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home location))
    let interpolated:=fun w:E=>c30rTod5GenuineNativeTemporalCutoff (raw w) (model w) (originalPhysicalRatioCutoffProfile false w)
    live=ᶠ[𝓝 z]interpolated ∧ actualPhysicalFullMetricJet live z=actualPhysicalFullMetricJet interpolated z ∧
    ∀K≥0,‖actualPhysicalFullMetricJet interpolated z-actualPhysicalFullMetricJet model z‖≤K*ε →
      ‖actualPhysicalFullMetricJet live z-actualPhysicalFullMetricJet model z‖≤K*ε:=by
  intro C ε E₀ a β r y h Z X B W location pts Jac pos pull ep launch ang tar room band late small raw model live interpolated
  obtain ⟨area,gr,mr,cr⟩:=the_actual_room_book_of_the_installed_original_double_pays_all_three_written_extreme_switch_germs_and_the_whole_true_coordinate_cocycle_on_either_closed_transition_page N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side ss up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book installed first last b p₀ z ep launch ang tar room band late small
  have kindW:W.kind location=.switch (R.label j):=rfl
  have written:live=ᶠ[𝓝 z]interpolated:=by
    filter_upwards [area,gr,mr,cr] with w hw hg hm hc
    have hwritten:live w=c30rTod5GenuineNativeTemporalCutoff ((pull (W.G location s)) w) ((pull (W.M location s)) w) (W.cut location (pos w)):=
      (the_installed_physical_double_in_its_real_signed_switch_room_reads_the_nonlinear_ADM_formula_in_its_original_scaled_coframe W location (R.label j) kindW s sS (pts w) hw.1 (Jac w) hw.2.1 (Jac w 0 0) hw.2.2.1 rfl hw.2.2.2).1
    rw [hwritten]
    change c30rTod5GenuineNativeTemporalCutoff ((pull (W.G location s)) w) ((pull (W.M location s)) w) (W.cut location (pos w)) = c30rTod5GenuineNativeTemporalCutoff (raw w) (model w) (originalPhysicalRatioCutoffProfile false w)
    change ((pull (W.G location s)) w)=raw w at hg
    change ((pull (W.M location s)) w)=model w at hm
    change W.cut location (pos w)=originalPhysicalRatioCutoffProfile false w at hc
    rw [hg,hm,hc]
  have jets:actualPhysicalFullMetricJet live z=actualPhysicalFullMetricJet interpolated z:=by
    apply Prod.ext
    · exact written.self_of_nhds
    · funext i;exact congrArg (fun A:E→L[ℝ]Matrix Ix4 Ix4 ℝ=>A (eAxis i)) written.fderiv_eq
  refine ⟨written,jets,?_⟩
  intro K _ price
  rwa [jets]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_full_first_jet_of_the_actual_installed_extreme_switch_on_both_pages_of_its_closed_ratio_cut_is_exactly_the_genuine_nonlinear_ADM_interpolation_of_its_original_physical_field_and_its_parameterized_canonical_cap
