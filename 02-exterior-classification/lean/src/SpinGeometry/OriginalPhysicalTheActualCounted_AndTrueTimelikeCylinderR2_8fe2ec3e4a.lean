import C30RSeatSpin.OriginalPhysicalTheSameCountedExtremeModelAndItsActualFinalAlphaGraphProduceTheCompleteLocalMeasuredDiracPricesR2
import C30RSeatSpin.OriginalPhysicalTheGenuineCountedExtremeEndSuppliesOneTrueLateADMBookAndThePhysicalAmbientJetsOnEveryCompactPartOfItsNativeAnnulusR3
import C30RSeatSpin.OriginalPhysicalTheActualExtremeUnitSlabPaysItsUniformScalarFromItsTrueFixedAlphaTimeLegAndTheTwoOriginalHeightJets
import C30RSeatSpin.OriginalPhysicalTheSameFixedAlphaZeroTimeColumnIsTheOriginalTimeMinusDriftAndKeepsItsNegativeRankNormR3

/-! The true measured extreme end uses the same original branch and
rescaled final height. The original local model pays its own raw ADM
fields and all needed ambient derivatives. Its exact moving phase
identifies the graph on the same physical spacetime. Thus all measured
Dirac prices use this same original final graph and its two buffered
height estimates, without a separate intrinsic curvature hypothesis. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge ChartCovariance RestHarmonic
open Recovery StationaryRicci StationaryTransform StationaryPrimitive StationaryRotation KNConverse SpinClifford
open C30RSeatEnds EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace W S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

set_option maxHeartbeats 12000000 in
theorem the_original_counted_extreme_end_and_the_very_same_two_buffered_height_jets_supply_every_measured_Dirac_price_without_an_extra_intrinsic_curvature_bound
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
 ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ→(∀x,0<Γ x)→ActualOriginalScreenSolenoidalDensity A Γ→
 OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
 ∀(driftField:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (driftField y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))→
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ→(∀x,Φ (x,0)=x)→
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) driftField)→(∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))→
 (∀s y,Γ (Φ (y,s))=Γ y)→
 (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w)→
 (∃a>0,∀x,Φ (x,a)=x)→
 (∀s y,Γ (D.P.eval s y)=Γ y)→(∀s t y,D.P.eval s (Φ (y,t))=Φ (D.P.eval s y,t))→
 OriginalActualCorotatingChargedGaussianMetric A Γ Φ→

 letI : ChartedSpace W (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
 ∀ (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (phase : ℝ) (i : ↥c.val)
   (K Kplus : Set Y),IsCompact K→IsCompact Kplus→K⊆interior Kplus→Kplus⊆Metric.ball (chartAt Y i i) (A i).d→
 ∀(s : ℝ→W→M) (η : ℝ→W→↥c.val) (v : ℝ→W→ℝ) (L : ℝ),0≤L→
 let χ := chartAt Y i
 let W₀ := originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK)
 let U₀ := originalCylinderAxisCL ⁻¹' (Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus)
 let r := actualEndFixedAlphaRadius
 let a := actualEndFixedAlphaDirection
 let X := originalChargedScaledCorotatingEvent j i Γ Φ
 let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H adm σ
 let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H adm σ phase
 let h := fun n=>restMassActualNativeSpatialSectionPull (s n) g
 (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
 TendstoUniformlyOn v (fun _=>0) atTop U₀ →
 TendstoUniformlyOn (fun n=>fderiv ℝ (v n)) (fun _=>0) atTop U₀ →
 (∀ᶠ n in atTop,ContDiffOn ℝ ∞ (v n) U₀ ∧ ContMDiffOn NativeSpaceModel STModel ∞ (s n) U₀ ∧
   (∀y∈U₀,(∃q,s n y=(σ q).val) ∧
     s n y=X (Real.exp (-n)) (originalChargedNativePhaseVector (v n y,r y,χ (η n y))) ∧
     Φ (η n y,r y*v n y)=χ.symm (a y)) ∧
   (∀x∈U₀,∀z : Tangent,z≠0→0<spinPhysicalQuadratic (h n x) z) ∧
   (∀x∈U₀,∀i,let p:=fun y=>normCutSpatialPartial (v n) y i;
       |p x|≤L ∧ ∀j,|normCutSpatialPartial p x j|≤L)) →
 (∃h₀ : SpatialCov2,ContinuousOn h₀ W₀ ∧ (∀x∈W₀,0<(h₀ x).det) ∧ TendstoUniformlyOn h h₀ atTop W₀) ∧
 ∃L≥0,∀ᶠ n in atTop,∀x∈W₀,
   (∀j k : Ix3,|restMassActualNativeSpatialSectionPull (s n) (fun m=>(pair m).2) x j k|≤L ∧
     |restMassActualNativeSpatialSectionPull (s n) (fun m=>(pair m).1) x j k|≤L) ∧
   (∀j : Ix3,|g (s n x) (adm.a⁻¹ • H.T (s n x))
     (mfderiv NativeSpaceModel STModel (s n) x (endUnitAxis j))|≤L) ∧
   |actualNativeFullScalarCurvature (h n) x|≤L := by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 letI : ChartedSpace W (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
 letI : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
 intro Q j A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso per station comm static
 intro σ phase i K Kplus Kc Kpc buf room s η v L Ln χ W₀ U₀ r a X g pair h sec ss v0 dv0 physical
 obtain ⟨c₀,hc₀⟩ := c.property
 have geo := (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 c₀
 letI : T2Space (ActualS1OriginalLabel H) := H.original_exterior_actual_separated_completion_is_Hausdorff
 letI : T2Space (edgeOf R.sectionSet) := inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI : T2Space ↥c.val := inferInstanceAs (T2Space ↥c.val)
 letI : CompactSpace ↥c.val := isCompact_iff_compactSpace.mp (hc₀ ▸ geo.2.1)
 letI : Nonempty ↥c.val := ⟨⟨c₀,hc₀ ▸ mem_connectedComponent⟩⟩
 letI : ConnectedSpace ↥c.val := isConnected_iff_connectedSpace.mp (hc₀ ▸ geo.2.2.1)
 letI : SecondCountableTopology ↥c.val := ChartedSpace.secondCountable_of_sigmaCompact Y (M:=↥c.val)
 letI : MeasurableSpace ↥c.val := borel _
 letI : BorelSpace ↥c.val := ⟨rfl⟩
 obtain ⟨hor,_,_,_,all⟩ :=
   the_same_genuine_counted_extreme_end_owns_one_true_late_ADM_book_the_full_physical_model_and_uniform_ambient_two_jets_on_every_compact_part_of_its_own_annulus
     adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso per station comm static
 let K' := Icc (Real.exp (-1)/2) 2×ˢKplus
 have kp : 0<Real.exp (-1)/2 := by positivity
 have foot : K'⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d :=
   fun _ hz=>⟨kp.trans_le hz.1.1,room hz.2⟩
 obtain ⟨n₀,V',Vo,Vsub,Pc,lim,lor,models,fields,prices⟩:=all i K' (isCompact_Icc.prod Kpc) foot
 let t := originalSharpCorotatingWrittenVelocity D.P.eval up i
 let α := adm.a⁻¹
 let G₀ := actualCorotatingLimitingMetric A Γ driftField Φ i
 let aH := fun z=>hor (χ.symm (chargedGaussianAngleProjection z))
 let Utrace := fun z=>
   let x := aH z
   let f := -(α^2*chartB G₀ z (t 0 z) (t 0 z))
   Complex.mk ((1-f+(α*x.1)^2+(α*x.2.1)^2)/2) (-(α^2*x.2.2)/2)
 let P₀ := fun z=>(G₀ z,α • t 0 z,Utrace z)
 let f := actualFixedAlphaOriginalNativeTurn i Φ (-1)
 let W' := fun n : ℝ=>max n n₀
 let s' := fun n=>s (W' n)
 let v' := fun n=>v (W' n)
 let X' := fun n=>X (Real.exp (-(W' n)))
 let T' := fun n z=>α • t (Real.exp (-(W' n))) z
 let S₀ := originalNativeAllTimeRadiusAngle ⁻¹' K'
 have Id : ∀ᶠ n in atTop,W' n=n :=
   (eventually_ge_atTop n₀).mono (fun n hn=>max_eq_left hn)
 have kt : Kplus⊆χ.target := fun y hy=>(A i).sub ((A i).ball (Metric.ball_subset_closedBall (room hy)))
 have WU : W₀⊆U₀ := by
   intro x hx
   exact ⟨⟨(show Real.exp (-1)/2<Real.exp (-1) by linarith [Real.exp_pos (-1)]).trans_le hx.1.1,
     hx.1.2.trans_lt (by norm_num)⟩,buf hx.2⟩
 have Uopen : IsOpen U₀ := (isOpen_Ioo.prod isOpen_interior).preimage originalCylinderAxisCL.continuous
 have v0' : TendstoUniformlyOn v' (fun _=>0) atTop U₀ := by
   intro B Bu
   filter_upwards [v0 B Bu,Id] with n hn eq x hx
   change ((0:ℝ),v (W' n) x)∈B
   rw [eq]
   exact hn x hx
 have dv0' : TendstoUniformlyOn (fun n=>fderiv ℝ (v' n)) (fun _=>0) atTop U₀ := by
   intro B Bu
   filter_upwards [dv0 B Bu,Id] with n hn eq x hx
   change ((0:W→L[ℝ]ℝ),fderiv ℝ (v (W' n)) x)∈B
   rw [eq]
   exact hn x hx
 have lim' : TendstoUniformlyOn (fun n z=>(restMassActualNativeSpacetimeTensorPull (X' n) H.g z,T' n z,
      (1-knActualRawPhysicalMarkedErnst H adm (X' n z))/2)) P₀ atTop S₀ := by
   intro B Bu
   filter_upwards [lim B Bu,Id] with n ready eq z hz
   change (P₀ z,(restMassActualNativeSpacetimeTensorPull (X (Real.exp (-(W' n)))) H.g z,
     α • t (Real.exp (-(W' n))) z,(1-knActualRawPhysicalMarkedErnst H adm (X (Real.exp (-(W' n))) z))/2))∈B
   rw [eq]
   exact ready z hz
 have zModel (x : W) (hx : x∈U₀) :
     let z := actualGraphTiltedRepackImmersion (fun _=>0) x
     ∃(γ : Y→L[ℝ]Y→L[ℝ]ℝ) (γ₀ : ℝ) (drift y₀ : Y),
       0<γ₀ ∧ 0<r x ∧ (∀u w,γ u w=γ w u) ∧ (∀u,u≠0→0<γ u u) ∧
       (P₀ z).2.1=originalChargedFixedAlphaPhaseLinear (0,0,y₀) ∧
       ∀j k : Ix4,(P₀ z).1 j k=actualNHDegenerateStaticTimeModel γ γ₀ (r x) drift
         (originalLinearPhaseReading (eAxis j)) (originalLinearPhaseReading (eAxis k)) := by
   intro z
   have zRead : z=actualOriginalFixedAlphaPhaseEquiv (0,originalCylinderAxisCL x) := by
     apply actualOriginalFixedAlphaPhaseEquiv.symm.injective
     rw [actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply]
     rfl
   have coordinate : originalNativeAllTimeRadiusAngle z=originalCylinderAxisCL x := by
     rw [zRead]
     exact congrArg Prod.snd (actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply (0,originalCylinderAxisCL x))
   have co : axisRead 1 z=r x := congrArg Prod.fst coordinate
   have zS : z∈S₀ := by
     change originalNativeAllTimeRadiusAngle z∈K'
     rw [coordinate]
     exact ⟨⟨hx.1.1.le,hx.1.2.le⟩,interior_subset hx.2⟩
   obtain ⟨γ,γ₀,drift,v,gp,rp,sym,positive,velocity,rows⟩:=models z zS
   refine ⟨γ,γ₀,drift,v,gp,co ▸ rp,sym,positive,velocity,?_⟩
   intro j k
   have m := rows j k
   rw [co] at m
   exact m

 have zNeg (x : W) (hx : x∈U₀) :
     actualCoordinatePull f (actualOriginalAmbientRankPrimitives ∘ P₀)
       (actualGraphTiltedRepackImmersion (fun _=>0) x) 0 0<0 := by
   let z := actualGraphTiltedRepackImmersion (fun _=>0) x
   let y := a x
   let rr := r x
   have zRead : z=actualOriginalFixedAlphaPhaseEquiv (0,rr,y) := by
     apply actualOriginalFixedAlphaPhaseEquiv.symm.injective
     rw [actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply]
     rfl
   have coords : originalNativeAllTimeRadiusAngle z=(rr,y) := by
     rw [zRead]
     exact congrArg Prod.snd (actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply (0,rr,y))
   have cr : axisRead 1 z=rr := congrArg Prod.fst coords
   have cy : chargedGaussianAngleProjection z=y := congrArg Prod.snd coords
   have ypos : y∈Kplus := interior_subset hx.2
   have angle : y∈χ.target := kt ypos
   have zp : z∈S₀ := by
     change originalNativeAllTimeRadiusAngle z∈K'
     rw [coords]
     exact ⟨⟨hx.1.1.le,hx.1.2.le⟩,ypos⟩
   have rp : 0<rr := kp.trans hx.1.1
   obtain ⟨_,_,_,w₀,_,_,_,_,phaseTime,_⟩ := models z zp
   let w := chargedNativePhysicalDriftVector (A i).A (Γ ∘ χ.symm) y
   let γ := originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
   have wRead : w=mfderiv PC PC χ (χ.symm y) (driftField (χ.symm y)) := by
     have cur := read i (χ.symm y) (χ.map_target angle)
       (by rw [χ.right_inv angle]; exact room ypos)
     change mfderiv PC PC χ (χ.symm y) (driftField (χ.symm y)) =
       chargedNativePhysicalDriftVector (A i).A (Γ ∘ χ.symm) (χ (χ.symm y)) at cur
     rw [χ.right_inv angle] at cur
     exact cur.symm
   have allSlots (k l : Ix4) :
       G₀ z k l=actualNHDegenerateStaticTimeModel γ (Γ (χ.symm y)) rr w
         (originalLinearPhaseReading (eAxis k)) (originalLinearPhaseReading (eAxis l)) := by
     have full :=
       the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart
         A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso static
         i z (cr.symm ▸ rp) (cy.symm ▸ room ypos) k l
     rw [cr,cy] at full
     exact full
   have square :=
     the_true_fixed_alpha_zero_time_axis_remains_strictly_timelike_in_its_literal_original_rank_one_metric
       i Φ driftField sm init grp ic rr y angle G₀ (fun z=>α • t 0 z) Utrace
       γ (Γ (χ.symm y)) (gp _) rp w w₀ wRead (by rw [←zRead]; exact phaseTime)
       (by rw [←zRead];exact (lor z zp).2.2.2) (by rw [←zRead];exact allSlots)
   change actualCoordinatePull f (actualOriginalAmbientRankPrimitives ∘ P₀) z 0 0<0
   rw [zRead]
   exact square.2
 obtain ⟨Lcurv,Cn,curv⟩ :=
   the_same_actual_fixed_alpha_unit_slab_has_its_true_uniform_intrinsic_curvature_from_its_actual_negative_time_leg_and_the_two_original_height_jets
     atTop adm σ i Φ sm init grp K Kplus Kc Kpc buf kt X' T' s' v' V' Vo P₀ Pc L Ln Vsub sec ss
     (fun n=>(fields (W' n) (le_max_right _ _)).1)
     (fun n=>(fields (W' n) (le_max_right _ _)).2.1)
     (fun n=>(fields (W' n) (le_max_right _ _)).2.2.1)
     (fun B Bc Bsub=>by obtain ⟨C,Cn,price⟩:=prices B Bc Bsub; exact ⟨C,Cn,fun n=>price (W' n) (le_max_right _ _)⟩)
     lim' lor zModel zNeg v0' dv0'
     (Filter.Eventually.of_forall fun n z hz=>(fields (W' n) (le_max_right _ _)).2.2.2 z (Vsub hz))
     (by
       filter_upwards [physical,Id] with n hn eq
       obtain ⟨vS,sS,body,pos,rate⟩ := hn
       refine ⟨?_,?_,?_,?_,?_,?_⟩
       · simpa only [v',eq] using vS
       · simpa only [s',eq] using sS
       · intro x hx
         have e := the_same_actual_negative_alpha_turn_reproduces_the_literal_physical_final_graph_event_as_a_germ
           i Φ init grp (X (Real.exp (-n))) (s n) (v n) (η n) x
           ((Uopen.eventually_mem hx).mono (fun y hy=>(body y hy).2))
         simpa only [s',X',v',eq,Function.comp_apply] using e.self_of_nhds
       · intro x hx; simpa only [s',eq] using (body x hx).1
       · intro x hx; simpa only [s',eq] using pos x hx
       · intro x hx; simpa only [v',eq] using rate x hx)
 have actualCurv : ∀ᶠ n in atTop,∀x∈W₀,|actualNativeFullScalarCurvature (h n) x|≤Lcurv := by
   filter_upwards [curv,Id] with n valid eq x hx
   simpa only [s',h,eq] using valid x hx
 have ds : ∀ᶠ n in atTop,∀x∈W₀,DifferentiableAt ℝ (v n) x := by
   filter_upwards [physical] with n p x hx
   exact (p.1.contDiffAt (Uopen.mem_nhds (WU hx))).differentiableAt (by simp)
 have geom : ∀ᶠ n in atTop,∀x∈W₀,∀ᶠ y in 𝓝 x,(∃q,s n y=(σ q).val) ∧
     s n y=X (Real.exp (-n)) (originalChargedNativePhaseVector (v n y,r y,χ (η n y))) ∧
     Φ (η n y,r y*v n y)=χ.symm (a y) := by
   filter_upwards [physical] with n p x hx
   exact (Uopen.eventually_mem (WU hx)).mono (fun y hy=>p.2.2.1 y hy)
 exact the_same_original_counted_extreme_end_and_the_actual_final_maximal_graph_in_its_true_alpha_room_produce_the_complete_local_measured_Dirac_end_prices
   adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso per station comm
   static σ phase i K Kplus Kc Kpc buf room s η v Lcurv Cn sec ss ds (v0.mono WU) (dv0.mono WU) geom actualCurv

#print axioms the_original_counted_extreme_end_and_the_very_same_two_buffered_height_jets_supply_every_measured_Dirac_price_without_an_extra_intrinsic_curvature_bound
end
end EMClassification.Tod3.C30RSeatFlux
