import C30RTod5TheTrueDegenerateClosedSwitchReadsItsActiveFirstJetFromTheSameCanonicalCapOnlyInsideTheActualReceivingAngle
import C30RSeatEndsTheActualInstalledExtremeClosedAnnuliOfTheSameCountedDoubleInheritPositivePhysicalGraphPressureAndBothTrueMeanCurvatureSignsFromTheirOwnChargedCanonicalJetR3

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

set_option maxHeartbeats 0 in
/-- The first jet estimate is for the *actual* installed switch,
read in the same real material frame. All the angular formulas
are consumed only on the receiving chart that contains the point. -/
theorem c30rTod5_the_same_true_extreme_shoulder_supplies_its_active_first_jet_and_bound_in_the_material_room_with_no_off_chart_assumption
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
  (parameter:∀η∈(θ j.1 j.2).target,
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
    DifferentiableAt ℝ raw z→DifferentiableAt ℝ model z→
    ∀K≥0,‖actualPhysicalFullMetricJet interpolated z-actualPhysicalFullMetricJet model z‖≤K*ε →
      DifferentiableAt ℝ live z ∧ (live z).transpose=live z ∧
      ‖actualPhysicalFullMetricJet live z-actualPhysicalFullMetricJet model z‖≤K*ε:=by
  intro C ε E₀ a β r y h Z X B W location pts Jac pos pull ep launch ang tar room band late small raw model live interpolated rd md K Kp close
  have arc:=c30rTod5_the_actual_active_extreme_first_jet_is_its_true_nonlinear_ADM_interpolation_without_an_off_chart_cap_formula
    N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side ss up orient
    R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book installed first last b p₀ z ep launch ang tar room band late small
  obtain ⟨area,rawRead,modelRead,_⟩:=c30rTod5_the_same_installed_extreme_room_owns_its_three_true_switch_germs_using_only_its_original_angular_target
    N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side ss up orient
    R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book installed first last b p₀ z ep launch ang tar room band late small
  obtain ⟨inRoom,unit,t0,trow⟩:=area.self_of_nhds
  have kindW:W.kind location=.switch (R.label j):=rfl
  obtain ⟨rg,mg,sy⟩:=
    the_true_receiving_switch_has_temporal_raw_and_model_matrices_and_the_actual_installed_tensor_is_symmetric_in_its_original_rescaled_foliated_coframe
      W location (R.label j) kindW s sS (pts z) inRoom (Jac z) unit t0 trow
  have rawOK:raw z∈genuineTemporalTerminalMatrixRoom:=by
    have hr₀:pull (W.G location s) z=raw z:=rawRead.self_of_nhds
    rw [←hr₀];exact rg
  have modelOK:model z∈genuineTemporalTerminalMatrixRoom:=by
    have hm₀:pull (W.M location s) z=model z:=modelRead.self_of_nhds
    rw [←hm₀];exact mg
  let χ:=originalPhysicalRatioCutoffProfile false
  have cd:DifferentiableAt ℝ χ z:=by
    change DifferentiableAt ℝ (fun w:E=>Real.smoothTransition (2*(1-(axisRead 1) w))) z
    have sd:ContDiff ℝ ∞ (fun w:E=>Real.smoothTransition (2*(1-(axisRead 1) w))):=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (axisRead 1).contDiff))
    exact sd.differentiable (by simp) z
  let q:=fun w:E=>(raw w,model w,χ w)
  have qd:DifferentiableAt ℝ q z:=rd.prodMk (md.prodMk cd)
  have inside:q z∈genuineTemporalTerminalSwitchRoom:=⟨rawOK,modelOK,mem_univ _⟩
  obtain ⟨_,oo,sm,_⟩:=
    the_same_nonlinear_physical_ADM_rim_switch_and_its_actual_first_jet_are_smooth_on_their_own_open_temporal_Lorentz_room
  have actDiff:DifferentiableAt ℝ live z:=
    (((sm.contDiffAt (oo.mem_nhds inside)).differentiableAt (by simp)).comp z qd).congr_of_eventuallyEq arc.1
  exact ⟨actDiff,sy,arc.2.2 K Kp close⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_true_extreme_shoulder_supplies_its_active_first_jet_and_bound_in_the_material_room_with_no_off_chart_assumption
