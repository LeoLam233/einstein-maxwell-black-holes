import C30RSeatEndsTheParameterizedCapScreenWrittenInTheActualGaussianLaunchChartIsPreciselyTheTransformedIntrinsicScreenOfTheSameMaterialAngularActionAndTraceR2
import C30RSeatEndsTheIntrinsicErnstScreenAndTheActualCanonicalCapSeedReadTheSamePositiveParameterAtEveryPointOfItsTrueRotatedReceivingAngleChart
import C30RSeatEndsAllPointwisePhysicalReceivingAndFlightConditionsPersistOnOneTrueOpenGermThroughoutTheClosedNormalizedExtremeSwitchIncludingTheUnroundedBandEndpointsR3
import C30RSeatEndsTheOneActualInstalledRawSwitchFieldReadsItsTrueTerminalMetricAndFirstJetUnderAnyGenuineSpacetimeReparametrizationOnItsWholePositiveOverlap
import C30RSeatEndsTheLiteralCutoffOfTheInstalledRadialDoubleInBothGenuinePagesHasOneFixedRatioProfileAndAnActualUniformFirstDerivativeIndependentOfTheLateCut
import C30RTod5TheRegisteredOriginalCollarGeometryAndEndModelsProduceTheWholePhysicalDoubleR4
import C30RSeatEndsTheActualInstalledADMSwitchOfTheChargedExtremeEndHasOneUniformPhysicalFirstJetErrorOnEveryCofinalSignedCutFromItsGenuineAnnularWordsAndTheSameRatioModel

namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ContinuousLinearMap Matrix Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M U C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
variable {H:ClassificationInput (M:=M) (S:=U)}{K:Set (C30RBase H)}{d:K→ℝ}{T I:Type*}[Fintype I]
variable {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
variable {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S:Set ℝ}


/-- On every actual positive live point of either switched page this is equality
of both installed tensors in the same genuine coordinates. The old input rows
are the actual original physical seed in its receiving angle; the scalar/tensor
parameter formulas are those produced for every cut by the bare cofinal family.
The unbounded old angular translation is handled intrinsically. -/
theorem c30rTod5_all_sixteen_installed_extreme_cap_slots_are_its_literal_ernst_limit_from_the_same_physical_angles_on_the_chart_target
  {j₀:ℝ→ℝ×C→M}(A₀:(i:C)→OriginalNativeChargedHorizonRoom H j₀ i)
  (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R S)
  (j:T)(s:ℝ)(sS:s∈S)(kind:F.kind (R.label j)=.degenerate)
  (up:Bool)(σ side gap ε:ℝ)(orient:∀t,orientedStationaryTime up t=σ*t)(sg:σ^2=1)(ss:side^2=1)(gp:0<gap)(ep:0<ε)
  (gunit:F.gapUnits (R.label j)=gap)(tunit:F.timeUnits (R.label j)=1)
  (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
  (Φ:ℝ×C→C)(smoothW:ContMDiff (RModel.prod PC) PC ∞ Φ)(W₀:∀x,Φ (0,x)=x)
  (comm:∀t u x,P.eval t (Φ (u,x))=Φ (u,P.eval t x))(Γ:C→ℝ)(tr:C→ℝ×ℝ×ℝ)
  (iso:∀t x u v,actualOriginalChargedTangentGram A₀ (P.eval t x)
      (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=actualOriginalChargedTangentGram A₀ x u v)
  (gi:∀t x,Γ (P.eval t x)=Γ x)(ti:∀t x,tr (P.eval t x)=tr x)
  (θ:OpenPartialHomeomorph C Ω)(forward:ContMDiffOn PC PC ∞ θ θ.source)(back:ContMDiffOn PC PC ∞ θ.symm θ.target)
  (original:∀y∈θ.source,
    O.Γ j (1,θ y)=Γ y ∧
    (∀v w:Ω,O.γ j (1,θ y) v w=actualOriginalChargedTangentGram A₀ y
      (mfderiv PC PC θ.symm (θ y) v) (mfderiv PC PC θ.symm (θ y) w)) ∧
    O.Y j (1,θ y)=σ • deriv (fun t:ℝ=>θ (P.eval t y)) 0 ∧
    O.W j (1,θ y)=σ • mfderiv PC PC θ y (mfderiv RModel PC (fun t:ℝ=>Φ (t,y)) 0 (1:ℝ)))
  (parameter:∀η∈θ.target,
    let g:=O.γ j (1,η)
    let v:=O.Y j (1,η)
    let u:=tr (θ.symm η)
    let h:=actualAngularCapCanonicalFactor s (g v v) u.1 u.2.1 u.2.2
    F.Γ j (s,η)=h*O.Γ j (1,η) ∧ F.γ j (s,η)=h • c30rTod5NativeSharpEndScreen g v (actualAngularCapJitter s) ∧
    F.Y j (s,η)=O.Y j (1,η) ∧ F.W j (s,η)=O.W j (1,η))
  (i:C)(z:E):
  let c:=chartAt Ω i
  let a:=c30rTod5CanonicalTravelSlots z
  let β:=a.2.2
  let x:=c.symm β
  let q:=-a.1/ε
  let y:=P.eval q x
  let h:=actualChargedExtremeSignedSwitchInverse L σ side gap ε P θ i
  let Z:=(actualAxisRepack (h z)).2
  let cap:=fun t:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack t).2
  β∈Metric.ball (c i) (A₀ i).d→y∈θ.source→0<a.2.1→
  Z∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target→
  c30rTod5PhysicalSignedEndRadius (F.scale (R.label j)) ((L.symm Z).1/gap)=ε*a.2.1→
  mfderiv PC PC c x (mfderiv RModel PC (fun t:ℝ=>Φ (t,x)) 0 (1:ℝ))=
    chargedNativePhysicalDriftVector (A₀ i).A (Γ∘c.symm) β→
  actualCoordinatePull h cap z=originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up i s z:=by
  intro c a β x q y h Z cap live ys rp target radius wR
  let γ:=actualOriginalChargedTangentGram A₀
  let X:=fun v:C=>mfderiv RModel PC (fun t:ℝ=>P.eval (σ*t) v) 0 (1:ℝ)
  let W:=fun v:C=>mfderiv RModel PC (fun t:ℝ=>Φ (t,v)) 0 (1:ℝ)
  let Q:=fun v:C=>γ v (X v) (X v)
  let Hs:=fun p:ℝ=>fun v:C=>actualAngularCapCanonicalFactor p (Q v) (tr v).1 (tr v).2.1 (tr v).2.2
  let Gs:=fun p:ℝ=>fun v:C=>Hs p v*Γ v
  let gs:=fun (p:ℝ)(v:C)(u w:TangentSpace PC v)=>
     let l:=actualAngularCapJitter p
     Hs p v*(γ v u w-l*(2+l*Q v)/(1+l*Q v)^2*γ v (X v) u*γ v (X v) w)
  have keep:=the_stationary_motion_of_the_original_charged_angular_room_has_its_true_corotating_vector_and_its_entire_canonical_parameter_family_of_screen_isometries P flow Φ smoothW W₀ comm σ γ Γ tr iso gi ti
  have gIso:∀t m u v,gs s (P.eval t m) (mfderiv PC PC (P.eval t) m u) (mfderiv PC PC (P.eval t) m v)=gs s m u v:=fun t m=> (keep.2.2 s t m).2
  have nIso:Gs s y=Gs s x:=(keep.2.2 s q x).1
  have carry:∀t m,mfderiv PC PC (P.eval t) m (W m)=W (P.eval t m):=keep.1
  let η:=(L.symm Z).2
  have qeq:-(σ*(σ*a.1/ε))=q:=by
    change -(σ*(σ*a.1/ε))= -a.1/ε
    field_simp;linear_combination -a.1*sg
  have eta:η=θ y:=by
    dsimp only [η,Z,h,actualChargedExtremeSignedSwitchInverse]
    simp only [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
    change θ (P.eval (-(σ*(σ*a.1/ε))) x)=θ (P.eval q x)
    rw [qeq]
  obtain ⟨OΓ,Oγ,OY,OW⟩:=original y ys
  have paid:=the_true_rotated_angle_readings_of_the_fixed_native_cap_seed_and_its_own_three_potential_Ernst_deformation_are_the_intrinsic_screen_on_every_original_receiving_tangent P flow θ forward back σ s y ys γ Γ tr (O.γ j (1,θ y)) (O.Y j (1,θ y)) (O.Γ j (1,θ y)) Oγ OY OΓ
  have par:=parameter (θ y) (θ.map_source ys)
  simp only [θ.left_inv ys] at par
  have normal:F.Γ j (s,η)=Gs s x:=by rw [eta,par.1];exact paid.1.trans nIso
  have screen:∀v w:Ω,F.γ j (s,η) v w=gs s y (mfderiv PC PC θ.symm (θ y) v) (mfderiv PC PC θ.symm (θ y) w):=by
    intro v w;rw [eta,par.2.1];exact paid.2 v w
  have ffY:F.Y j (s,η)=σ • deriv (fun t:ℝ=>θ (P.eval t y)) 0:=by rw [eta,par.2.2.1,OY]
  have ffW:F.W j (s,η)=σ • mfderiv PC PC θ y (W y):=by rw [eta,par.2.2.2];exact OW
  let pσ:=fun z:ℝ×C=>P.eval (σ*z.1) z.2
  have mult:ContMDiff RModel RModel ∞ (fun t:ℝ=>σ*t):=contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)
  have psm:ContMDiff (RModel.prod PC) PC ∞ pσ:=flow.comp ((mult.comp contMDiff_fst).prodMk contMDiff_snd)
  have id0:∀v:C,pσ (0,v)=v:=by intro v;simp [pσ,P.zero]
  let g:=originalChargedAngularGram (A₀ i).A (chargedGaussianAngleInjection β)
  let Y:=fderiv ℝ (fun w:ℝ×Ω=>c (P.eval (σ*w.1) (c.symm w.2))) (0,β) (1,0)
  let pot:=tr x
  let l:=(1-s)/(1+s)
  let U:=actualExtremeSharpCanonicalAngularWeight s (g Y Y) pot.1 pot.2.1 pot.2.2
  let k:=U • c30rTod5NativeSharpEndScreen g Y l
  have cost:=the_genuine_degenerate_positive_parameter_cap_screen_reads_every_material_tangent_in_the_actual_launch_chart_as_the_same_angular_form_used_by_the_original_scaled_four_metric A₀ pσ psm id0 tr i β live s
  have coeff:Hs s x=U:=cost.1
  have kread:∀u v:Ω,k u v=gs s x (mfderiv PC PC c.symm β u) (mfderiv PC PC c.symm β v):=cost.2.2
  have ksym:∀u v:Ω,k u v=k v u:=by
    intro u v
    change U*(g u v-c30rTod5NativeEndRankCoefficient l (g Y Y)*(g Y u*g Y v))=
      U*(g v u-c30rTod5NativeEndRankCoefficient l (g Y Y)*(g Y v*g Y u))
    have hg:g u v=g v u:=by simp only [g,originalChargedAngularGram_apply,chargedTrueScreenG];ring
    rw [hg];ring
  have βt:β∈c.target:=(A₀ i).sub ((A₀ i).ball (Metric.ball_subset_closedBall live))
  have pull:=the_physical_cap_side_of_the_actual_installed_double_in_its_true_signed_inverse_coordinates_is_exactly_the_stationary_limit_of_the_original_degenerate_end F j s sS kind σ side gap ε sg ss gp ep gunit tunit P flow θ forward back i (gs s) W (Gs s) gIso carry z βt ys rp target radius normal screen ffY ffW k kread ksym
  ext b v
  have answer:=the_explicit_canonical_extreme_limit_on_this_original_corotating_writer_is_the_same_metric_whose_actual_area_and_horizontal_normal_density_are_computed A₀ Γ tr P.eval up i s z b v
  simp only [orient] at answer
  change originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up i s z b v=
      actualNHDegenerateStaticTimeModel k (U*Γ x) a.2.1 (chargedNativePhysicalDriftVector (A₀ i).A (Γ∘c.symm) β) _ _ at answer
  rw [answer,pull,wR]
  change actualNHDegenerateStaticTimeModel k (Hs s x*Γ x) a.2.1 _ _ _=_
  rw [coeff]
end
end EMClassification.C30RSeatEnds


namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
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
theorem c30rTod5_every_genuine_signed_extreme_switch_reads_its_actual_raw_and_its_canonical_cap_germs_with_no_off_chart_identity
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

    (native:letI:=H.actualOrbitChartedSpace;∀p u,u∈(A.core p).source→u.val∈(extChartAt CutModel p).source ∧ L (A.core p u)=(extChartAt CutModel p) u.val)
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
    let cap:=fun w:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack w).2
    let raw:=fun w:E=>c30rTod5RawFromOneActualOriginalHome N Q₀ C (.inr j) b p₀ s (actualAxisRepack w).2
    let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
    0<ε→β z∈Metric.ball (E₀ k) (A₀ k).d→y z∈(θ j.1 j.2).source→
    Z z∈(C.chart (.inr j)).target→Z z∈C.trueTransitionDomain (.inr j) (.inl (b,p₀))→
    r z∈Icc (1/2:ℝ) 1→l < -Real.log (ε*r z)→Γ (y z)*(ε*r z)∈Ioo (0:ℝ) η→
    actualCoordinatePull h raw=ᶠ[𝓝 z] restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s) ∧
    actualCoordinatePull h cap=ᶠ[𝓝 z] originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s:=by
  intro C ε E₀ a β r y h Z cap raw X ep deep ys tgt seam window late small
  have target(v:Ω)(hv:v∈Metric.ball (E₀ k) (A₀ k).d):v∈E₀.target:=(A₀ k).sub ((A₀ k).ball (Metric.ball_subset_closedBall hv))
  have near:=every_real_positive_normalized_extreme_switch_point_on_either_sheet_has_a_full_open_germ_of_physical_flight_and_receiving_coordinates_with_its_literal_radius
      (A:=A) (L:=L) σ side g ε l η sign ss gp ep P flow (θ j.1 j.2) forward back Γ gs k (A₀ k).d j z deep (target _ deep) ys tgt window late small
  have abss:|side|=1:=by rcases sq_eq_one_iff.mp ss with hh|hh <;> simp [hh]
  have equality(w:E):P.eval (-(σ*(σ*(a w).1/ε))) (E₀.symm (β w))=y w:=by
    change P.eval _ _=P.eval (-(a w).1/ε) _
    congr 1
    field_simp;linear_combination -(a w).1*sign
  have ev:X=ᶠ[𝓝 z](c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C (.inr j)∘h):=by
    filter_upwards [near] with w hh
    rcases hh with ⟨_,wc,wy,wt,wp,wl,wh,_,_,_,_,_⟩
    exact (the_explicit_inverse_of_the_actual_charged_scaled_extreme_room_reads_the_identical_original_four_dimensional_event_on_either_positive_signed_switch_of_its_own_installed_cut N e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side abss w wt ep wp wc ((equality w).symm ▸ wy) wl (by rw [equality];exact wh)).symm
  have dh:∀ᶠ w in 𝓝 z,DifferentiableAt ℝ h w:=by
    filter_upwards [near] with w hh using hh.2.2.2.2.2.2.2.2.1
  refine ⟨the_actual_raw_side_of_the_installed_switch_is_the_literal_four_tensor_on_the_same_terminal_writer_after_its_genuine_spacetime_change_on_the_entire_positive_germ N Q₀ A L native (.inr j) p₀ b s h X z seam (Filter.Eventually.self_of_nhds dh) dh ev,?_⟩
  filter_upwards [near] with w hh
  rcases hh with ⟨bd,bt,yr,wt,wp,_,_,hr,_,_,_,_⟩
  have bx:E₀ (E₀.symm (β w))=β w:=E₀.right_inv bt
  have wx:=wr (E₀.symm (β w)) (E₀.map_target bt) (bx.symm ▸ bd)
  rw [bx] at wx
  exact c30rTod5_all_sixteen_installed_extreme_cap_slots_are_its_literal_ernst_limit_from_the_same_physical_angles_on_the_chart_target A₀ O F j s sS kind up σ side g ε orient sign ss gp ep gunit tunit P flow (fun t:ℝ×Y j.1=>Φ (t.2,t.1)) smoothW W₀ comm Γ tr iso invP ti (θ j.1 j.2) forward back original parameter k w bd yr (by linarith) wt (by rw [scale];exact hr) wx

end
end EMClassification.C30RSeatEnds


namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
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
theorem c30rTod5_the_same_installed_extreme_room_owns_its_three_true_switch_germs_using_only_its_original_angular_target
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
    (∀ᶠ w in 𝓝 z,pts w∈W.room location ∧ IsUnit (Jac w).det ∧ Jac w 0 0≠0 ∧ ∀i:Ix3,Jac w 0 i.succ=0) ∧
    pull (W.G location s)=ᶠ[𝓝 z] restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s) ∧
    pull (W.M location s)=ᶠ[𝓝 z] originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s ∧
    (fun w=>W.cut location (pos w))=ᶠ[𝓝 z] originalPhysicalRatioCutoffProfile false:=by
  intro C ε E₀ a β r y h Z X B W location pts Jac pos pull ep deep ys target area window late small
  have home:W.home location=.inr j:=rfl
  have kindW:B.kind location=.switch (R.label j):=rfl
  have good(v:Ω)(hv:v∈Metric.ball (E₀ k) (A₀ k).d):v∈E₀.target:=(A₀ k).sub ((A₀ k).ball (Metric.ball_subset_closedBall hv))
  have near:=every_real_positive_normalized_extreme_switch_point_on_either_sheet_has_a_full_open_germ_of_physical_flight_and_receiving_coordinates_with_its_literal_radius
      (A:=A) (L:=L) σ side g ε l η sign ss gp ep P flow (θ j.1 j.2) forward back Γ gs k (A₀ k).d j z deep (good _ deep) ys target window late small
  have hz:DifferentiableAt ℝ h z:=near.self_of_nhds.2.2.2.2.2.2.2.2.1
  have zc:ContinuousAt Z z:=continuous_snd.continuousAt.comp (actualAxisRepack.continuous.continuousAt.comp hz.continuousAt)
  have ptc:ContinuousAt pts z:=((C.chart (.inr j)).continuousOn_symm.continuousAt ((C.chart (.inr j)).open_target.mem_nhds target)).comp zc
  have inroom:∀ᶠ w in 𝓝 z,pts w∈W.room location:=ptc ((W.openRoom location).mem_nhds area)
  have posEq(w:E)(wt:Z w∈(C.chart (.inr j)).target):pos w=Z w:=by
    change C.chart (W.home location) ((C.chart (.inr j)).symm (Z w))=_
    rw [home,(C.chart (.inr j)).right_inv wt]
  have on0:(pts z)∈(C.chart (.inr j)).source:=(C.chart (.inr j)).map_target target
  have old:(pts z)∈(C.chart (.inl (b,p₀))).source:=B.oldInside location (by rw [kindW];trivial) area
  have seam:Z z∈C.trueTransitionDomain (.inr j) (.inl (b,p₀)):=by
    have read:=(C.true_transition_reads_the_same_point (.inr j) (.inl (b,p₀)) (pts z) on0 old).1
    rwa [(C.chart (.inr j)).right_inv target] at read
  obtain ⟨gr,mr⟩:=c30rTod5_every_genuine_signed_extreme_switch_reads_its_actual_raw_and_its_canonical_cap_germs_with_no_off_chart_identity N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side ss up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book.native b p₀ z ep deep ys target seam window late small
  have sg:σ≠0:=by intro q;rw [q] at sign;norm_num at sign
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [near,inroom] with w hh hw
    rcases hh with ⟨_,_,_,_,_,_,_,_,_,unit,time,space⟩
    exact ⟨hw,unit,(show Jac w 0 0≠0 by rw [show Jac w 0 0=σ/ε from time];exact div_ne_zero sg ep.ne'),space⟩
  · filter_upwards [near,gr] with w hh eq
    change (Jac w).transpose * (W.G location s (pos w)) * Jac w=_
    rw [posEq w hh.2.2.2.1]
    exact eq
  · filter_upwards [near,mr] with w hh eq
    change (Jac w).transpose * (W.M location s (pos w)) * Jac w=_
    rw [posEq w hh.2.2.2.1]
    change (Jac w).transpose * book.model j s (Z w) * Jac w=_
    rw [installed];exact eq
  · refine (the_cutoff_of_the_actual_installed_original_filling_and_its_differential_are_exactly_independent_of_the_true_radius_and_page_in_each_scaled_ratio_chart B location (R.label j) kindW false ε g ep gp pts z first last ?_).1
    filter_upwards [near,inroom] with w hh room
    refine ⟨room,?_⟩
    have read:C.chart (.inr j) (pts w)=Z w:=(C.chart (.inr j)).right_inv hh.2.2.2.1
    have axis:(pts w).val.1=(L.symm (Z w)).1:=by
      rw [←read];change _=(L.symm (L (A.writtenDoubleChart (.inr j) (pts w)))).1
      rw [L.symm_apply_apply];rfl
    have unsigned:|(pts w).val.1|=D.radius (pts w).val.2.val:=by
      obtain ⟨⟨b',q⟩,eq⟩:=(pts w).property
      have f:(pts w).val.1=(if b' then D.radius q.val else -D.radius q.val):=(congrArg Prod.fst eq).symm
      have gq:q=(pts w).val.2:=congrArg Prod.snd eq
      have non : 0 ≤ D.radius q.val := A.dnonneg q
      rw [f,←gq];cases b' <;>simpa only [Bool.false_eq_true,if_false,if_true,abs_neg] using abs_of_nonneg non
    change D.radius (pts w).val.2.val=g*ε*(axisRead 1 w-1/4)
    rw [←unsigned,axis]
    have u:(L.symm (Z w)).1=side*g*ε*(axisRead 1 w-1/4):=by
      dsimp only [Z,h,actualChargedExtremeSignedSwitchInverse]
      simp only [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply];rfl
    have abss:|side|=1:=by rcases sq_eq_one_iff.mp ss with hs|hs <;> simp [hs]
    have rm:0<axisRead 1 w-1/4:=sub_pos.mpr hh.2.2.2.2.1
    rw [u];simp only [abs_mul,abss,one_mul,abs_of_pos gp,abs_of_pos ep,abs_of_pos rm]
end
end EMClassification.C30RSeatEnds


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
theorem c30rTod5_the_actual_active_extreme_first_jet_is_its_true_nonlinear_ADM_interpolation_without_an_off_chart_cap_formula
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
    live=ᶠ[𝓝 z]interpolated ∧ actualPhysicalFullMetricJet live z=actualPhysicalFullMetricJet interpolated z ∧
    ∀K≥0,‖actualPhysicalFullMetricJet interpolated z-actualPhysicalFullMetricJet model z‖≤K*ε →
      ‖actualPhysicalFullMetricJet live z-actualPhysicalFullMetricJet model z‖≤K*ε:=by
  intro C ε E₀ a β r y h Z X B W location pts Jac pos pull ep launch ang tar room band late small raw model live interpolated
  obtain ⟨area,gr,mr,cr⟩:=c30rTod5_the_same_installed_extreme_room_owns_its_three_true_switch_germs_using_only_its_original_angular_target N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side ss up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book installed first last b p₀ z ep launch ang tar room band late small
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
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_actual_active_extreme_first_jet_is_its_true_nonlinear_ADM_interpolation_without_an_off_chart_cap_formula
