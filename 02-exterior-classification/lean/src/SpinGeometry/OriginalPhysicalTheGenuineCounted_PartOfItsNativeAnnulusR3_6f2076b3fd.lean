import C30RSeatSpin.OriginalPhysicalTheSameCountedExtremeEndDirectlySuppliesItsOriginalAmbientErnstLimitAndAllFivePhysicalFieldBudgetsToTheFinalCylinderR2
import C30RSeatSpin.OriginalPhysicalTheTruePositiveDilationFieldPricesProduceOneNativeClockFreeAmbientTwoJetBoundForAllSmallActualScales
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedExtremeMetricAndADMGaugeProduceTheActualLorentzianPositiveGapPrimitiveLimitR2
import Mathlib.Topology.Compactness.LocallyCompact

/-! The actual counted extreme model supplies the genuine written
metric, normalized original stationary vector and unchanged ADM Ernst
values needed by the final section. Uniform two-jets are obtained on
each compact part of the true annulus, after one common threshold fixed
by the original end and independent of that compact part. This is the
physical zero-time reference limit, not a new deformation or graph. -/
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

set_option maxHeartbeats 14000000 in
theorem the_same_genuine_counted_extreme_end_owns_one_true_late_ADM_book_the_full_physical_model_and_uniform_ambient_two_jets_on_every_compact_part_of_its_own_annulus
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

 ∃horizon:↥c.val→V₃,ContMDiff PC 𝓘(ℝ,V₃) ∞ horizon ∧ (∀s y,horizon (D.P.eval s y)=horizon y) ∧ (∀s y,horizon (Φ (y,s))=horizon y) ∧
 ∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d→

 let π: E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let foot := π ⁻¹' K
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let G₀:=actualCorotatingLimitingMetric A Γ driftField Φ i
 let t:=originalSharpCorotatingWrittenVelocity D.P.eval up i
 let aH := fun z=>horizon ((chartAt Y i).symm (chargedGaussianAngleProjection z))
 let α:=adm.a⁻¹
 let U₀ := fun z=>
   let x := aH z
   let f := -(α^2*chartB G₀ z (t 0 z) (t 0 z))
   Complex.mk ((1-f+(α*x.1)^2+(α*x.2.1)^2)/2) (-(α^2*x.2.2)/2)
 let T := fun x z=>α • t x z
 let ε := fun s : ℝ=>Real.exp (-s)
 let P := fun s z=>(restMassActualNativeSpacetimeTensorPull (X (ε s)) H.g z,T (ε s) z,
   (1-knActualRawPhysicalMarkedErnst H adm (X (ε s) z))/2)
 let P₀ := fun z=>(G₀ z,T 0 z,U₀ z)
 let old := fun n=>actualOriginalEndClockFreeWrittenAmbient
   (restMassActualNativeSpacetimeTensorPull (X (ε n)) H.g) (T (ε n))
   (fun z=>(1-knActualRawPhysicalMarkedErnst H adm (X (ε n) z))/2)
 ∃ (a : ℝ) (V' : Set E),IsOpen V' ∧ foot⊆V' ∧ ContinuousOn P₀ V' ∧
   TendstoUniformlyOn P P₀ atTop foot ∧
   (∀z∈foot,(P₀ z).1.transpose=(P₀ z).1 ∧ (P₀ z).1.det<0 ∧
     0<actualOriginalAmbientRankGap (P₀ z) ∧ (P₀ z).2.2≠0) ∧
   (∀z∈foot,∃ (γ : Y→L[ℝ]Y→L[ℝ]ℝ) (Γ₀ : ℝ) (drift v : Y),
     0<Γ₀ ∧ 0<axisRead 1 z ∧ (∀u w,γ u w=γ w u) ∧ (∀u,u≠0→0<γ u u) ∧
     T 0 z=originalChargedFixedAlphaPhaseLinear (0,0,v) ∧
     ∀i j : Ix4,G₀ z i j=actualNHDegenerateStaticTimeModel γ Γ₀ (axisRead 1 z) drift
       (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j))) ∧
   (∀n≥a,ContMDiffOn NativeSpaceTimeModel STModel ∞ (X (ε n)) V' ∧
     (∀z∈V',mfderiv NativeSpaceTimeModel STModel (X (ε n)) z (T (ε n) z)=α • H.T (X (ε n) z)) ∧
     (∀i j,ContDiffOn ℝ ∞ (fun z=>old n z i j) V') ∧
     ∀z∈V',(P n z).2.2≠0 ∧
       1+H.g (X (ε n) z) (α • H.T (X (ε n) z)) (α • H.T (X (ε n) z))≠0) ∧
   (∀J : Set E,IsCompact J→J⊆foot→∃B≥0,∀n≥a,∀z∈J,∀i j,let g:=fun w=>old n w i j;
     |g z|≤B ∧ ‖fderiv ℝ g z‖≤B ∧ ‖fderiv ℝ (fderiv ℝ g) z‖≤B) := by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso per station comm static
 obtain ⟨hor,horS,horP,horW,endPrice⟩ :=
   the_actual_extreme_end_on_its_prescribed_physical_radius_angle_annulus_supplies_the_complete_original_ambient_input_for_the_final_measured_cylinder
     adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso per station comm static
 obtain ⟨ref,_,_,_,jetPrice⟩ :=
   the_same_genuine_extreme_physical_writer_and_its_three_original_ADM_primitive_fields_pay_uniform_joint_word_bounds_and_linear_errors_on_every_compact_spatial_annulus_at_all_times
     adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso per station comm static
 refine ⟨hor,horS,horP,horW,?_⟩
 intro i K Kc fl π foot X G₀ t aH α U₀ T' ε P P₀ old
 obtain ⟨q,hq⟩:=c.property
 have eqC : connectedComponent q=c.val := hq
 have core := (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 q
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (eqC ▸ core.2.1)
 letI:Nonempty ↥c.val:=⟨⟨q,eqC ▸ mem_connectedComponent⟩⟩
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (eqC ▸ core.2.2.1)
 letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Y (M:=↥c.val)
 letI:MeasurableSpace ↥c.val:=borel _
 letI:BorelSpace ↥c.val:=⟨rfl⟩
 let χ:=chartAt Y i
 let room := Ioi (0:ℝ)×ˢMetric.ball (χ i) (A i).d
 have roomO : IsOpen room := isOpen_Ioi.prod Metric.isOpen_ball
 obtain ⟨KK,KKc,Ksub,KKr⟩ := exists_compact_between Kc roomO fl
 let good := π ⁻¹' KK
 let V' := π ⁻¹' interior KK
 have Go : IsOpen V' := isOpen_interior.preimage π.continuous
 have Fo : foot⊆V' := fun _ hz=>Ksub hz
 have Vg : V'⊆good := by
    intro z hz
    change π z∈KK
    exact interior_subset (show π z∈interior KK from hz)
 obtain ⟨O,Oopen,gO,p₀c,pLim,pReal,_,_,raw⟩ := endPrice i KK KKc KKr
 obtain ⟨δ,dpos,U,Uopen,gU,phys,Gj,Tj,Fj⟩ := jetPrice i KK KKc KKr
 obtain ⟨lo,late⟩ := eventually_atTop.1 raw
 let δ' := min δ (Real.exp (-lo))
 have dp : 0<δ' := lt_min dpos (Real.exp_pos _)
 let l0 := max lo (1-Real.log (min δ' 1))
 have md : 0<min δ' 1 := lt_min dp one_pos
 have small (n : ℝ) (hn : l0≤n) : ε n∈Ioo (0:ℝ) (min δ' 1) := by
   refine ⟨Real.exp_pos _,?_⟩
   rw [←Real.exp_log md]
   apply Real.exp_lt_exp.mpr
   have t : 1-Real.log (min δ' 1)≤n := (le_max_right _ _).trans hn
   change -n<Real.log (min δ' 1)
   linarith only [t]
 have dδ : δ'≤δ := min_le_left _ _
 have qq (e : ℝ) (he : e∈Ioo (0:ℝ) δ') (z : E) (hz : z∈V') :
     1/2≤1+H.g (X e z) (α • H.T (X e z)) (α • H.T (X e z)) := by
   have lt₀ : e<Real.exp (-lo) := he.2.trans_le (min_le_right _ _)
   have lg := Real.log_lt_log he.1 lt₀
   rw [Real.log_exp] at lg
   have high : lo≤-Real.log e := by linarith only [lg]
   obtain ⟨_,_,_,_,_,_,_,q,_⟩ := late (-Real.log e) high z (Vg hz)
   have eps_eq : ε (-(Real.log e))=e :=
     (congrArg Real.exp (neg_neg (Real.log e))).trans (Real.exp_log he.1)
   have q' : 1/2≤1+H.g (X (ε (-(Real.log e))) z) (α • H.T (X (ε (-(Real.log e))) z))
     (α • H.T (X (ε (-(Real.log e))) z)) := q
   rwa [eps_eq] at q'
 have modelRow (z : E) (hz : z∈good) :
     ∃ (γ : Y→L[ℝ]Y→L[ℝ]ℝ) (Γ₀ : ℝ) (drift v : Y),
      0<Γ₀ ∧ 0<axisRead 1 z ∧ (∀u w,γ u w=γ w u) ∧ (∀u,u≠0→0<γ u u) ∧
      T' 0 z=originalChargedFixedAlphaPhaseLinear (0,0,v) ∧
      ∀j k : Ix4,G₀ z j k=actualNHDegenerateStaticTimeModel γ Γ₀ (axisRead 1 z) drift
        (originalLinearPhaseReading (eAxis j)) (originalLinearPhaseReading (eAxis k)) := by
   let y := chargedGaussianAngleProjection z
   have rad : 0<axisRead 1 z := (KKr hz).1
   have own : y∈Metric.ball (χ i) (A i).d := (KKr hz).2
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
   obtain ⟨sym,pos⟩ := genuine_original_launch_screen_bilinear_positive i (A i) (owns i).1 y own
   refine ⟨γ,Γ₀,w,α • ξ,gp _,rad,sym,pos,exactT,?_⟩
   intro a b
   exact the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart
     A owns Γ gs gp pde radial driftField Φ read sm init ic grp inv iso static i z rad own a b
 have signs (z : E) (hz : z∈good) :
     (P₀ z).1.transpose=(P₀ z).1 ∧ (P₀ z).1.det<0 ∧ 1≤actualOriginalAmbientRankGap (P₀ z) ∧
       (1:ℝ)/2≤(P₀ z).2.2.re ∧ (P₀ z).2.2≠0 := by
   obtain ⟨γ,γ₀,w,v,gp0,rp,s,p,Tv,rows⟩ := modelRow z hz
   have Uread : (P₀ z).2.2.re=(1+chartB (fun _=>(P₀ z).1) 0 (P₀ z).2.1 (P₀ z).2.1+
       (α*(aH z).1)^2+(α*(aH z).2.1)^2)/2 := by
     change (1- -(α^2*chartB G₀ z (t 0 z) (t 0 z))+(α*(aH z).1)^2+(α*(aH z).2.1)^2)/2=
       (1+chartB (fun _=>G₀ z) 0 (α • t 0 z) (α • t 0 z)+(α*(aH z).1)^2+(α*(aH z).2.1)^2)/2
     simp only [map_smul,_root_.smul_apply,smul_eq_mul,neg_neg]
     have raw (a b : E) : chartB (fun _=>G₀ z) 0 a b=chartB G₀ z a b := by rw [chartB_eval,chartB_eval]
     rw [raw]
     ring
   exact the_original_extreme_positive_screen_and_its_actual_ADM_real_Ernst_row_force_the_four_lorentzian_positive_gap_primitive_limit_prices
     (P₀ z) γ γ₀ (axisRead 1 z) gp0 rp w v (α*(aH z).1) (α*(aH z).2.1) s p Tv rows Uread
 let pref := fun (k : Fin 3) (z : E)=>originalSharpADMPotentialSlot k
   (ref (χ.symm (chargedGaussianAngleProjection z)))
 have refGap (z : E) (hz : z∈good) :
     1/2≤actualOriginalClockFreeBookGap α (actualSharpEndBookOfTrace 0 G₀ (t 0) pref z) := by
   have eq : actualOriginalClockFreeBookGap α (actualSharpEndBookOfTrace 0 G₀ (t 0) pref z)=
        actualOriginalAmbientRankGap (P₀ z) := by
     unfold actualOriginalClockFreeBookGap actualSharpEndBookOfTrace
     rw [the_true_field_book_stationary_square_of_any_limiting_matrix_is_its_actual_bilinear_value_on_the_same_written_velocity]
     change 1-α^2*(-chartB G₀ z (t 0 z) (t 0 z))=1+chartB (fun _=>G₀ z) 0 (α • t 0 z) (α • t 0 z)
     simp only [map_smul,_root_.smul_apply,smul_eq_mul]
     have raw (a b : E) : chartB (fun _=>G₀ z) 0 a b=chartB G₀ z a b := by rw [chartB_eval,chartB_eval]
     rw [raw]
     ring
   rw [eq]
   exact (by norm_num : (1:ℝ)/2≤1).trans (signs z hz).2.2.1
 have restrict (J : Set E) (Jgood : J⊆good) (g : ℝ→E→ℝ) (h : E→ℝ)
     (price : OriginalPhysicalSharpJetOnRoom good U δ g h) :
     OriginalPhysicalSharpJetOnRoom J V' δ' g h := by
   have vU : V'⊆U := Vg.trans gU
   refine ⟨fun e he=>(price.1 e ⟨he.1,he.2.trans_le dδ⟩).mono vU,
     price.2.1.mono vU,?_⟩
   intro word
   obtain ⟨B,Bn,C,Cn,est⟩:=price.2.2 word
   exact ⟨B,Bn,C,Cn,fun e z hz=>est ⟨e.val,⟨e.property.1,e.property.2.trans_le dδ⟩⟩ z (Jgood hz)⟩
 have Gprice (J : Set E) (Jc : IsCompact J) (Jv : J⊆V') :=
   the_actual_original_metric_velocity_and_three_ADM_word_prices_on_a_true_compact_room_give_all_small_dilations_one_physical_ambient_two_jet_estimate
     adm J V' Jc Go Jv δ' dp X t G₀ (t 0) pref
     (fun e he z hz=>(phys e ⟨he.1,he.2.trans_le dδ⟩).2.2 z (gU (Vg hz)))
     (fun a b=>restrict J (Jv.trans Vg) _ _ (Gj a b))
     (fun a=>restrict J (Jv.trans Vg) _ _ (Tj a))
     (fun k=>restrict J (Jv.trans Vg) _ _ (Fj k))
     (fun z hz=>refGap z (Vg (Jv hz))) qq
 have oldDiff (n : ℝ) (hn : l0≤n) (a b : Ix4) :
     ContDiffOn ℝ ∞ (fun z=>old n z a b) V' :=
   (Gprice ∅ isCompact_empty (empty_subset _)).1 (ε n) (small n hn) a b
 have modelHere : ∀z∈foot,∃ (γ : Y→L[ℝ]Y→L[ℝ]ℝ) (Γ₀ : ℝ) (drift v : Y),
     0<Γ₀ ∧ 0<axisRead 1 z ∧ (∀u w,γ u w=γ w u) ∧ (∀u,u≠0→0<γ u u) ∧
     T' 0 z=originalChargedFixedAlphaPhaseLinear (0,0,v) ∧
     ∀i j : Ix4,G₀ z i j=actualNHDegenerateStaticTimeModel γ Γ₀ (axisRead 1 z) drift
       (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j)) :=
   fun z hz=>modelRow z (Vg (Fo hz))
 refine ⟨l0,V',Go,Fo,p₀c.mono (Vg.trans gO),pLim.mono (Fo.trans Vg),?_,modelHere,?_,?_⟩
 · intro z hz
   obtain ⟨sy,neg,p,_,nz⟩ := signs z (Vg (Fo hz))
   exact ⟨sy,neg,zero_lt_one.trans_le p,nz⟩
 · intro n hn
   have zn : ε n∈Ioo (0:ℝ) δ := ⟨(small n hn).1,((small n hn).2.trans_le (min_le_left _ _)).trans_le dδ⟩
   obtain ⟨ws,_,_⟩ := phys (ε n) zn
   refine ⟨ws.mono (Vg.trans gU),?_,oldDiff n hn,?_⟩
   · intro z hz
     exact (late n ((le_max_left _ _).trans hn) z (Vg hz)).1
   · intro z hz
     obtain ⟨_,_,_,_,_,_,re,q,_⟩ := late n ((le_max_left _ _).trans hn) z (Vg hz)
     have nz : (P n z).2.2≠0 := by
       intro h
       change (1:ℝ)/4≤(P n z).2.2.re at re
       rw [h,Complex.zero_re] at re
       norm_num at re
     exact ⟨nz,(lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) q).ne'⟩
 · intro J Jc Jf
   obtain ⟨B,Bn,est⟩:=(Gprice J Jc (Jf.trans Fo)).2
   exact ⟨B,Bn,fun n hn=>est (ε n) (small n hn)⟩

#print axioms the_same_genuine_counted_extreme_end_owns_one_true_late_ADM_book_the_full_physical_model_and_uniform_ambient_two_jets_on_every_compact_part_of_its_own_annulus
end
end EMClassification.Tod3.C30RSeatFlux
