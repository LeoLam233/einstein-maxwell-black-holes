import C30RTod5TheTrueDegenerateClosedSwitchReadsItsActiveFirstJetFromTheSameCanonicalCapOnlyInsideTheActualReceivingAngle
import C30RTod5TheActualScaledExtremeFirstJetControlsItsPhysicalSignedSwitchThroughTheGenuineInverseDifferentialR2
import C30RSeatEndsTheRealAngularColumnsOfEitherSignedExtremeCapTransportItsActualIntrinsicScreenAndItsOriginalRotatingVectorThroughTheTrueStationaryTimeMapR3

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
theorem c30rTod5_the_same_installed_extreme_switch_is_timelike_in_the_true_stationary_minus_its_two_actual_angular_columns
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
    (K:Set (ℝ×Ω))(δ B₀:ℝ)(bp:0≤B₀)
    (margin:let w:=chargedNativePhysicalDriftVector (A₀ k).A (Γ∘(chartAt Ω k).symm)
      ∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
        ∀(G:Cov2)(h:E→E)(v:E)(ε a:ℝ),0<ε→ε<δ→a≠0→DifferentiableAt ℝ h z→
        fderiv ℝ h z (c30rTod5CanonicalTravelSlots.symm (1,0,(-axisRead 1 z) • w (chargedGaussianAngleProjection z)))=a • v→
        ‖actualPhysicalFullMetricJet (fun w=>(actualChartJacobian h w).transpose*(G w)*actualChartJacobian h w) z -
          actualPhysicalFullMetricJet (originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s) z‖≤B₀*ε→
        actualFillingPair4 (G z) v v<0)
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
    let v:=actualAxisRepack.symm (1,L (0,-(F.Y j (s,(L.symm (Z z)).2)+
      (ε*r z) • F.W j (s,(L.symm (Z z)).2))))
    ε<δ→(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
    ‖actualPhysicalFullMetricJet
        (fun w:E=>c30rTod5GenuineNativeTemporalCutoff (raw w) (model w) (originalPhysicalRatioCutoffProfile false w)) z -
      actualPhysicalFullMetricJet model z‖≤B₀*ε→
    actualFillingPair4 (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home location) (Z z)) v v<0:=by
  intro C ε E₀ a β r y h Z X B W location pts Jac pos pull ep launch ang tar room band late small raw model v εd inK price
  let G:=fun w:E=>W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home location) (pos w)
  have act:=c30rTod5_the_actual_active_extreme_first_jet_is_its_true_nonlinear_ADM_interpolation_without_an_off_chart_cap_formula
    N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side ss up orient
    R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter
    book installed first last b p₀ z ep launch ang tar room band late small
  have active:
      ‖actualPhysicalFullMetricJet (fun w=>(actualChartJacobian h w).transpose*(G w)*actualChartJacobian h w) z
      -actualPhysicalFullMetricJet model z‖≤B₀*ε:=act.2.2 B₀ bp price
  have eqYa:(L.symm (Z z)).2=(θ j.1 j.2) (y z):=by
    dsimp only [Z,h,actualChargedExtremeSignedSwitchInverse]
    simp only [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply]
    change θ j.1 j.2 (P.eval (-(σ*(σ*(a z).1/ε))) (E₀.symm (β z)))=θ j.1 j.2 (y z)
    rw [show -(σ*(σ*(a z).1/ε))= -(a z).1/ε by field_simp;linear_combination -(a z).1*sign] <;> rfl
  let x:=E₀.symm (β z)
  let w:=chargedNativePhysicalDriftVector (A₀ k).A (Γ∘E₀.symm) (β z)
  let w' := mfderiv PC PC (θ j.1 j.2) (y z) (mfderiv RModel PC (fun t:ℝ=>Φ (y z,t)) 0 (1:ℝ))
  let q:= -(a z).1/ε
  let Ydir:=deriv (fun t:ℝ=>(θ j.1 j.2) (P.eval t (y z))) 0
  have cb:β z∈E₀.target:=(A₀ k).sub ((A₀ k).ball (Metric.ball_subset_closedBall launch))
  have carry:= (the_stationary_motion_of_the_original_charged_angular_room_has_its_true_corotating_vector_and_its_entire_canonical_parameter_family_of_screen_isometries
    P flow (fun t:ℝ×Y j.1=>Φ (t.2,t.1)) smoothW W₀ comm σ
      (actualOriginalChargedTangentGram A₀) Γ tr iso invP ti).1 q x
  have Jw := (the_actual_chart_derivative_on_the_extreme_cap_transports_its_own_stationary_screen_and_spatial_rotation_at_every_old_time
    P flow E₀ (θ j.1 j.2) (contMDiffOn_chart (I:=PC) (x:=k)) (contMDiffOn_chart_symm (I:=PC) (x:=k))
    forward back q (β z) cb ang (actualOriginalChargedTangentGram A₀)
    (fun u=>mfderiv RModel PC (fun t:ℝ=>Φ (u,t)) 0 (1:ℝ)) (iso q x) carry).2.2
  have wx':mfderiv PC PC E₀ x (mfderiv RModel PC (fun t:ℝ=>Φ (x,t)) 0 (1:ℝ))=w:=by
    have A:=wr x (E₀.map_target cb) (by change E₀ (E₀.symm (β z))∈_;rwa [E₀.right_inv cb])
    change _=chargedNativePhysicalDriftVector (A₀ k).A (Γ∘E₀.symm) (E₀ (E₀.symm (β z))) at A
    rwa [E₀.right_inv cb] at A
  rw [wx'] at Jw
  have ns:side≠0:=by intro h;simpa [h] using ss
  have σn:σ≠0:=by intro h;simpa [h] using sign
  have el:=c30rTod5_the_actual_scaled_extreme_drift_line_maps_to_its_literal_time_one_stationary_minus_both_angular_columns
    L σ side g ε sign ns gp ep P flow (θ j.1 j.2) forward back k z cb ang w w' Jw
  have pay:=parameter ((θ j.1 j.2) (y z)) ((θ j.1 j.2).map_source ang)
  have iY:F.Y j (s,(L.symm (Z z)).2)=σ • Ydir:=by
    rw [eqYa,pay.2.2.1];exact (original (y z) ang).2.2.1
  have iW:F.W j (s,(L.symm (Z z)).2)=σ • w':=by
    rw [eqYa,pay.2.2.2];exact (original (y z) ang).2.2.2
  have derivative:
      fderiv ℝ h z (c30rTod5CanonicalTravelSlots.symm (1,0,(-axisRead 1 z) •
       chargedNativePhysicalDriftVector (A₀ k).A (Γ∘(chartAt Ω k).symm) (chargedGaussianAngleProjection z)))=(σ/ε) • v:=by
    change fderiv ℝ h z (c30rTod5CanonicalTravelSlots.symm (1,0,(-r z) • w))=(σ/ε) • v
    dsimp only [v]
    rw [iY,iW]
    exact el.2
  have neg:=margin z inK G h v ε (σ/ε) ep εd (div_ne_zero σn ep.ne') el.1 derivative active
  have pos_eq:pos z=Z z:=(C.chart (.inr j)).right_inv tar
  change actualFillingPair4 (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home location) (pos z)) v v<0 at neg
  rwa [pos_eq] at neg

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_installed_extreme_switch_is_timelike_in_the_true_stationary_minus_its_two_actual_angular_columns
