import C30RSeatSpin.OriginalPhysicalTheSameCountedExtremeEndDirectlySuppliesItsOriginalAmbientErnstLimitAndAllFivePhysicalFieldBudgetsToTheFinalCylinderR2
import C30RSeatSpin.OriginalPhysicalTheSameActualExtremeFinalGraphConsumesOneAmbientReceiptForItsPositiveGramBothFluxRowsAndScalarR2

/-! The local measured degenerate-end conditions of the final Dirac
argument follow from the one actual counted original model, once the
real final section has its rescaled maximal graph and curvature price.
No independent limiting positive metric or spacetime field is supplied. -/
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

private theorem genuine_original_launch_screen_bilinear_positive
    {H:ClassificationInput (M:=M) (S:=S)} {C:Type*}[TopologicalSpace C][ChartedSpace Y C]
    {j:ℝ→ℝ×C→M} (i:C) (A:OriginalNativeChargedHorizonRoom H j i)
    (owns:originalNativeHorizonRoomReadsOnePhysicalPositiveScreen A)
    (y:Y) (hy:y∈Metric.ball (chartAt Y i i) A.d) :
    let g := originalChargedAngularGram A.A (chargedGaussianAngleInjection y)
    (∀u w:Y,g u w=g w u) ∧ ∀u:Y,u≠0→0<g u u := by
  intro g
  let q := chargedGaussianAngleInjection y
  have c0 : actualSingleNullCollarRead q=(0,0,y) := by
    ext <;> simp [q,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
  have inside : q∈originalChargedGaussianWrittenRoom A.δ A.O := by
    rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,c0]
    have p : 0<A.δ := A.positive.1.trans_le A.width
    exact ⟨⟨neg_lt_zero.mpr p,p⟩,mem_univ _,A.ball (Metric.ball_subset_closedBall hy)⟩
  obtain ⟨p,d⟩:=owns.2.2.2.2.2 q inside
  let a := A.A.a q
  let b := A.A.b q
  let c := A.A.c q
  have ap : 0<a := p
  have det : 0<a*c-b^2 := d
  constructor
  · intro u w
    change originalChargedAngularGram A.A q u w=originalChargedAngularGram A.A q w u
    rw [originalChargedAngularGram_apply,originalChargedAngularGram_apply]
    unfold chargedTrueScreenG
    ring
  · intro u u₀
    have cost : 0<(a*u.1+b*u.2)^2+(a*c-b^2)*u.2^2 := by
      by_cases h : u.2=0
      · have n : u.1≠0 := fun w=>u₀ (Prod.ext w h)
        simpa only [h,mul_zero,add_zero,zero_pow (by decide : 2≠0)] using sq_pos_of_ne_zero (mul_ne_zero ap.ne' n)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos det (sq_pos_of_ne_zero h))
    change 0<originalChargedAngularGram A.A q u u
    rw [originalChargedAngularGram_apply]
    change 0<a*u.1*u.1+b*(u.1*u.2+u.2*u.1)+c*u.2*u.2
    apply (mul_pos_iff_of_pos_left ap).mp
    nlinarith only [cost]

set_option maxHeartbeats 2000000 in
theorem the_same_original_counted_extreme_end_and_the_actual_final_maximal_graph_in_its_true_alpha_room_produce_the_complete_local_measured_Dirac_end_prices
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
 ∀(s : ℝ→W→M) (η : ℝ→W→↥c.val) (v : ℝ→W→ℝ) (Lcurv : ℝ),0≤Lcurv→
 let χ := chartAt Y i
 let W₀ := originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK)
 let r := actualEndFixedAlphaRadius
 let a := actualEndFixedAlphaDirection
 let X := originalChargedScaledCorotatingEvent j i Γ Φ
 let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H adm σ
 let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H adm σ phase
 let h := fun n=>restMassActualNativeSpatialSectionPull (s n) g
 (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
 (∀ᶠ n in atTop,∀x∈W₀,DifferentiableAt ℝ (v n) x) →
 TendstoUniformlyOn v (fun _=>0) atTop W₀ →
 TendstoUniformlyOn (fun n=>fderiv ℝ (v n)) (fun _=>0) atTop W₀ →
 (∀ᶠ n in atTop,∀x∈W₀,∀ᶠ y in 𝓝 x,(∃q,s n y=(σ q).val) ∧
   s n y=X (Real.exp (-n)) (originalChargedNativePhaseVector (v n y,r y,χ (η n y))) ∧
   Φ (η n y,r y*v n y)=χ.symm (a y)) →
 (∀ᶠ n in atTop,∀x∈W₀,|actualNativeFullScalarCurvature (h n) x|≤Lcurv) →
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
 intro σ phase i K Kplus Kc Kpc buf room s η v Lcurv Lpos χ W₀ r a X g pair h sec ss ds vc dc eq sc
 obtain ⟨hor,_,_,_,endPrice⟩ :=
   the_actual_extreme_end_on_its_prescribed_physical_radius_angle_annulus_supplies_the_complete_original_ambient_input_for_the_final_measured_cylinder
     adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso per station comm static
 let K' := Icc (Real.exp (-1)/2) 2×ˢKplus
 have kp : 0<Real.exp (-1)/2 := by positivity
 have fit : K'⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d :=
   fun _ hz=>⟨kp.trans_le hz.1.1,room hz.2⟩
 have kt : Kplus⊆χ.target := fun y hy=>(A i).sub ((A i).ball (Metric.ball_subset_closedBall (room hy)))
 obtain ⟨O,Oo,inO,cont,conv,ur,B,Bn,prices⟩:=endPrice i K' (isCompact_Icc.prod Kpc) fit
 let coord : E→L[ℝ]ℝ×Y := (axisRead 1).prod chargedGaussianAngleProjection
 let S₀ := coord ⁻¹' K'
 let t := originalSharpCorotatingWrittenVelocity D.P.eval up i
 let G := actualCorotatingLimitingMetric A Γ driftField Φ i
 let hRead := fun z=>hor (χ.symm (chargedGaussianAngleProjection z))
 let α := adm.a⁻¹
 let U₀ := fun z=>
   let x := hRead z
   let f := -(α^2*chartB G z (t 0 z) (t 0 z))
   Complex.mk ((1-f+(α*x.1)^2+(α*x.2.1)^2)/2) (-(α^2*x.2.2)/2)
 let P₀ := fun z=> (G z,α • t 0 z,U₀ z)
 let z₀ := fun x:W=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL x)
 have coordinate (x:W) : coord (z₀ x)=originalCylinderAxisCL x :=
   congrArg Prod.snd (actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply (0,originalCylinderAxisCL x))
 have xIn (x:W) (hx:x∈W₀) : z₀ x∈S₀ := by
   change coord (z₀ x)∈K'
   rw [coordinate]
   exact ⟨⟨(show Real.exp (-1)/2≤Real.exp (-1) by linarith [Real.exp_pos (-1)]).trans hx.1.1,
     hx.1.2.trans (by norm_num)⟩,interior_subset (buf hx.2)⟩
 have graphModel (x:W) (hx:x∈W₀) :
     ∃(γ : Y→L[ℝ]Y→L[ℝ]ℝ) (γ₀ : ℝ) (drift y₀ : Y),
      0<γ₀ ∧ 0<r x ∧ (P₀ (z₀ x)).2.2≠0 ∧
      (∀u w: Y,γ u w=γ w u) ∧ (∀u : Y,u≠0→0<γ u u) ∧
      (P₀ (z₀ x)).2.1=originalChargedFixedAlphaPhaseLinear (0,0,y₀) ∧
      ∀j k : Ix4,(P₀ (z₀ x)).1 j k=actualNHDegenerateStaticTimeModel γ γ₀ (r x) drift
        (originalLinearPhaseReading (eAxis j)) (originalLinearPhaseReading (eAxis k)) := by
    obtain ⟨p,hp⟩:=c.property
    have cp:connectedComponent p=c.val:=hp
    have core:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 p
    letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cp ▸ core.2.1)
    letI:Nonempty ↥c.val:=⟨⟨p,cp ▸ mem_connectedComponent⟩⟩
    letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
    letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
    letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
    letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (cp ▸ core.2.2.1)
    letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Y (M:=↥c.val)
    letI:MeasurableSpace ↥c.val:=borel _
    letI:BorelSpace ↥c.val:=⟨rfl⟩
    let z := z₀ x
    let y := chargedGaussianAngleProjection z
    have co : axisRead 1 z=r x := congrArg Prod.fst (coordinate x)
    have rad : 0<r x := (Real.exp_pos (-1)).trans_le hx.1.1
    have own : y∈Metric.ball (chartAt Y i i) (A i).d := (fit (xIn x hx)).2
    let γ := originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
    let Γ₀ := Γ (χ.symm y)
    let w := chargedNativePhysicalDriftVector (A i).A (Γ ∘ χ.symm) y
    let plane := fun p : ℝ×Y=>χ (D.P.eval (orientedStationaryTime up p.1) (χ.symm p.2))
    let ξ := fderiv ℝ plane (0,y) (1,0)
    have exactT : α • t 0 z=originalChargedFixedAlphaPhaseLinear (0,0,α • ξ) := by
      unfold t originalSharpCorotatingWrittenVelocity ξ plane χ y
      simp only [zero_mul,zero_smul,zero_add]
      change α • (_ + _) = originalChargedNativePhaseVector (0,0,α • _)
      simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,smul_add,smul_smul]
    have Upos : U₀ z≠0 := by
      intro eq
      have ge : (1:ℝ)/2≤(U₀ z).re := ur z (xIn x hx)
      rw [eq,Complex.zero_re] at ge
      norm_num at ge
    obtain ⟨sym,positive⟩ := genuine_original_launch_screen_bilinear_positive i (A i) (owns i).1 y own
    refine ⟨γ,Γ₀,w,α • ξ,gp _,rad,Upos,sym,positive,exactT,?_⟩
    intro a b
    have row := the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart
      A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso static i z (co.symm ▸ rad) own a b
    rw [co] at row
    exact row
 refine the_same_actual_fixed_alpha_final_height_and_original_ambient_receipt_pay_the_true_positive_Gram_and_both_flux_rows_and_scalar_on_its_entire_unit_slab
   adm σ phase j Γ Φ i K Kplus Kc Kpc buf kt s η v (fun n z=>α • t (Real.exp (-n)) z) P₀ O Oo cont
   B Lcurv Bn Lpos sec ss sm init grp inO ds vc dc conv eq ?_ sc graphModel
 filter_upwards [prices] with s hs
 intro z hz
 obtain ⟨tv,tm,_,tb,U,φ,re,q,fields⟩:=hs z hz
 exact ⟨tm,tv,tb,fields,U,φ,re,q⟩

#print axioms the_same_original_counted_extreme_end_and_the_actual_final_maximal_graph_in_its_true_alpha_room_produce_the_complete_local_measured_Dirac_end_prices

end
end EMClassification.Tod3.C30RSeatFlux
