import C30RSeatEndsTheThreeSmoothSignedADMPotentialRepresentativesReadTheirActualMaxwellAndKillingAngularDerivativesAtTheRealHorizonByContinuityFromTheSamePositiveSideR2
import C30RSeatEndsTheSameEinsteinMaxwellGaussianSourceBeforeChoosingAnyPotentialAlreadyKillsBothTrueElectromagneticHodgeRowsAndBothAngularKomarRowsOfItsNormalStationaryVectorAtEverySheetPointR2
import C30RSeatEndsTheTwoTrueZeroAngularDerivativesOnEachSignedMaterialScreenDiskMakeTheOriginalTraceConstantOnTheWholeOriginalConnectedAngularBodyWithoutAnyGlobalSphereChoiceR2
import C30RSeatEndsTheSameOriginalOrdinaryGaussianSectorPaysEveryPhysicalMatrixAndFaradayTimeJetNeededByTheThreeStationaryPotentialsWithoutAnUnpaidKomarOrMaxwellFlatnessAssumptionR2
import C30RSeatEndsTheActualPositiveGaussChartHasAllTimeJetsOfItsThreeOriginalPeriodicADMPotentialsFromTheSamePhysicalMetricFieldsAndStationaryVectorAloneR4
import C30RSeatEndsTheRealOpenPositivePartOfOneAngularGaussianDiskContainsTheWholeSignedZeroFaceInItsClosureAtEveryActualAffineTimeR2
import C30RSeatEndsTheWholeSignedOrdinaryGaussianEndHasThePhysicalStationaryVectorOfItsOwnTrueTimeAndAngularActionWithAllGaussianTimeDerivativesIdenticallyZeroR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem on_a_nonrotating_original_horizon_the_three_signed_true_ADM_potentials_have_one_actual_constant_trace_on_its_entire_original_angular_body
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)
 (ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ) (fix:∀t y,D.P.eval t y=y):
 letI:ChartedSpace Y ↥c.val:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀δ:ℝ,0<δ→∀g:ℝ×(ℝ×↥c.val)→V₃,ContMDiff RRC 𝓘(ℝ,V₃) ∞ g→
 (∀r∈Ioo (0:ℝ) δ,∀v y,g (r,v,y)=(adm.electric (J r (v,y)),adm.magnetic (J r (v,y)),adm.twist (J r (v,y))))→
 ∀y z,g (0,0,y)=g (0,0,z):=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 obtain ⟨y₀,hc⟩:=c.property
 letI:PreconnectedSpace ↥c.val:=isPreconnected_iff_preconnectedSpace.mp (hc ▸ isPreconnected_connectedComponent (x:=y₀))
 intro Q J δ dp g gs read
 apply locally_constant_actual_readings_of_a_connected_physical_angular_trace_have_one_value_on_its_entire_original_body (fun i=>g (0,0,i))
 intro i
 let e:=chartAt Y i
 let K:=actualSingleNullCollarRead
 let L:=fun z:E=>g ((K z).1,(K z).2.1,e.symm (K z).2.2)
 obtain ⟨O,oo,center,et,ε,ep,field,all,inside⟩:=model.1 i
 let b:=e i
 obtain ⟨a,ap,ball⟩:=Metric.isOpen_iff.mp oo b center
 let β:E→L[ℝ]Y:=(axisRead 2).prod (axisRead 3)
 let X:=fun z:ℝ×(ℝ×Y)=>J z.1 (z.2.1,e.symm z.2.2)
 let Z:=X∘K
 let Ω:=K ⁻¹' (Ioo (-ε) ε×ˢ((univ:Set ℝ)×ˢO))
 have tube:=field.1
 obtain ⟨_,_,_,reg,_,_,_,_,_,_⟩:=tube
 have mm:=model
 obtain ⟨_,_,_,_,_,_,_,_,ps,_,_,_,_,_,_,_,_,half,_⟩:=mm
 obtain ⟨η,ηp,j,jread,motion,_⟩:=half
 let w:=min ε (min δ η)
 have wp:0<w:=lt_min ep (lt_min dp ηp)
 let B:=Metric.ball b a
 let W:=K ⁻¹' (Ioo (-w) w×ˢ((univ:Set ℝ)×ˢB))
 let U:=K ⁻¹' (Ioo (0:ℝ) w×ˢ((univ:Set ℝ)×ˢB))
 obtain ⟨wo,uo,uw,uc,un,face,tm,move⟩:=the_positive_interior_of_one_actual_original_angular_gaussian_disk_is_connected_and_approaches_every_point_of_the_entire_original_zero_radius_sheet w a wp ap b
 have big:W⊆Ω:=by
   intro z hz;have we:w≤ε:=min_le_left _ _
   exact ⟨⟨lt_of_le_of_lt (neg_le_neg we) hz.1.1,hz.1.2.trans_le we⟩,hz.2.1,ball hz.2.2⟩
 have tang(z:E)(hz:z∈W):β z∈e.target:=et (ball hz.2.2)
 have rw₀(z:E)(hz:z∈U): (K z).1∈Ioo (0:ℝ) δ:=⟨hz.1.1,hz.1.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
 have rw₁(z:E)(hz:z∈U): (K z).1∈Ioo (0:ℝ) η:=⟨hz.1.1,hz.1.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
 have sm:ContMDiffOn STModel STModel ∞ Z U:=fun x hx=>(reg x (big (uw hx))).1.1.contMDiffWithinAt
 have live:MapsTo Z U H.outside:=fun x hx=>inside _ ⟨hx.1.1,hx.1.2.trans_le (min_le_left _ _)⟩ _ (ball hx.2.2) _
 let plane:=fun q:ℝ×Y=>e (D.P.eval (orientedStationaryTime up q.1) (e.symm q.2))
 let ang:=fun z:Y=>fderiv ℝ plane (0,z) (1,0)
 let Y₀:=fun z:Y=>orientedStationaryTime up 1 • eAxis 0+(ang z).1 • eAxis 2+(ang z).2 • eAxis 3
 let Yf:=Y₀∘β
 obtain ⟨ys,yf,yt⟩:=the_actual_gaussian_stationary_vector_on_the_same_material_reading_has_every_signed_time_flat_order_before_any_field_or_potential_limit
   H J up (fun q:ℝ×↥c.val=>D.P.eval q.1 q.2) ps D.P.zero i
 have ytrue(x:E)(hx:x∈U):mfderiv STModel STModel Z x (Yf x)=H.T (Z x):=by
   apply yt x (tang x (uw hx)) ((reg x (big (uw hx))).1.1.mdifferentiableAt (by simp))
   intro s
   let rr:↥(Ioo (0:ℝ) η):=⟨(K x).1,rw₁ x hx⟩
   have m:=motion rr s ((K x).2.1,e.symm (β x))
   exact (jread rr _).symm.trans (m.trans (congrArg (H.flow.eval (orientedStationaryTime up s)) (jread rr _)))
 have noAng(x:E)(hx:x∈W):Yf x=orientedStationaryTime up 1 • eAxis 0:=by
   have he:plane=ᶠ[𝓝 (0,β x)] (Prod.snd:ℝ×Y→Y):=by
     have near:∀ᶠ q:ℝ×Y in 𝓝 (0,β x),q.2∈e.target:=continuous_snd.continuousAt (e.open_target.mem_nhds (tang x hx))
     filter_upwards [near] with q hq
     change e (D.P.eval _ (e.symm q.2))=q.2;rw [fix,e.right_inv hq]
   have hpr:fderiv ℝ (Prod.snd:ℝ×Y→Y) (0,β x)=ContinuousLinearMap.snd ℝ ℝ Y:=
     (ContinuousLinearMap.snd ℝ ℝ Y).fderiv
   have z:ang (β x)=0:=by change fderiv ℝ plane (0,β x) (1,0)=0;rw [he.fderiv_eq,hpr];rfl
   change orientedStationaryTime up 1 • eAxis 0+(ang (β x)).1 • eAxis 2+(ang (β x)).2 • eAxis 3=_
   rw [z];simp
 let gm:=restMassActualNativeSpacetimeTensorPull Z H.g;let em:=restMassActualNativeSpacetimeTensorPull Z H.F
 let f:=gncActualNormalizedRadialQuotient (fun z=>gm z 0 0)
 let l:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
 let h₂:=gncActualNormalizedRadialQuotient (fun z=>gm z 0 2);let h₃:=gncActualNormalizedRadialQuotient (fun z=>gm z 0 3)
 let G:=gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*l z) h₂ h₃ (fun z=>gm z 2 2) (fun z=>gm z 2 3) (fun z=>gm z 3 3)
 obtain ⟨met,det,flat⟩:=the_same_original_einstein_maxwell_gaussian_room_pays_every_real_time_flat_order_of_the_actual_signed_metric_matrix_and_all_sixteen_original_Faraday_slots H X κ T (orientedStationaryTime up T) ε O field all
 let arm:=fun z:E=>((K z).1,(K z).2.1,e.symm (β z))
 have armS:ContMDiffOn STModel RRC ∞ arm W:=by
   have ae:ContMDiffOn STModel PC ∞ (fun z:E=>e.symm (β z)) W:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).comp
     (contMDiff_iff_contDiff.mpr β.contDiff).contMDiffOn tang
   exact (contMDiff_iff_contDiff.mpr (axisRead 1).contDiff).contMDiffOn.prodMk
     ((contMDiff_iff_contDiff.mpr (axisRead 0).contDiff).contMDiffOn.prodMk ae)
 have lSmooth:ContDiffOn ℝ ∞ L W:=contMDiffOn_iff_contDiffOn.mp (gs.comp_contMDiffOn armS)
 let E₀:=fun z:E=>(L z).1;let B₀:=fun z:E=>(L z).2.1;let Ψ:=fun z:E=>(L z).2.2
 have lread(z:E)(hz:z∈U):L z=(adm.electric (Z z),adm.magnetic (Z z),adm.twist (Z z)):=read _ (rw₀ z hz) _ _
 let v₀:=orientedStationaryTime up 1
 let Y₁:E→E:=fun _=>v₀ • eAxis 0
 have yt₁(x:E)(hx:x∈U):mfderiv STModel STModel Z x (Y₁ x)=H.T (Z x):=by
   change mfderiv STModel STModel Z x (v₀ • eAxis 0)=_;rw [←noAng x (uw hx)];exact ytrue x hx
 obtain ⟨σ,_,rows⟩:=the_three_literal_original_Ernst_covectors_on_a_positive_native_room_still_read_the_derivatives_of_the_same_signed_traces_on_its_actual_relative_closure
    adm Z W U wo uo uw uc un sm live G em Y₁
    (fun i j=>(flat 0 i j).1.1.mono big) (fun i j=>(flat 0 i j).2.1.mono big) contDiffOn_const
    (fun z hz=>det z (big hz)) (fun _ hx=>met (big (uw hx))) (fun _ _=>rfl) yt₁ E₀ B₀ Ψ
    (contDiff_fst.comp_contDiffOn lSmooth) (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn lSmooth))
    (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn lSmooth))
    (fun x hx=>congrArg Prod.fst (lread x hx)) (fun x hx=>congrArg (fun z:V₃=>z.2.1) (lread x hx))
    (fun x hx=>congrArg (fun z:V₃=>z.2.2) (lread x hx))
 let Z₀:=c30rTod5LiftArmScreen
 have back(y:Y):K (Z₀ y)=(0,0,y):=by ext <;> simp [Z₀,c30rTod5LiftArmScreen,K,actualSingleNullCollarRead,axisRead,eAxis]
 have foot:MapsTo Z₀ B W:=by
   intro z hz;change K (Z₀ z)∈Ioo (-w) w×ˢ((univ:Set ℝ)×ˢB);rw [back]
   exact ⟨⟨neg_lt_zero.mpr wp,wp⟩,mem_univ _,hz⟩
 have costs(y:Y)(hy:y∈B)(j:Ix4)(hj:j=2∨j=3):
      chartPartial E₀ (Z₀ y) j=0 ∧ chartPartial B₀ (Z₀ y) j=0 ∧ chartPartial Ψ (Z₀ y) j=0:=by
   let x:=Z₀ y
   have zx:axisRead 1 x=0:=by simp [x,Z₀,c30rTod5LiftArmScreen,axisRead,eAxis]
   obtain ⟨e₁,e₂,e₃⟩:=rows x (foot hy) (face x (foot hy) zx)
   have k:=the_actual_original_gaussian_electrovac_equations_on_the_same_signed_room_force_the_normal_Komar_and_electromagnetic_rows_of_the_three_ADM_angular_differentials_to_vanish
     H X κ T (orientedStationaryTime up T) ε O field x (big (foot hy)) zx σ v₀ (E₀ x) (B₀ x) j hj
   change fderiv ℝ E₀ x (eAxis j)=0 ∧ fderiv ℝ B₀ x (eAxis j)=0 ∧ fderiv ℝ Ψ x (eAxis j)=0
   rw [e₁,e₂,e₃]
   exact ⟨k.1,k.2.1,by simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] using k.2.2⟩
 have val(y:Y):L (Z₀ y)=g (0,0,e.symm y):=by dsimp only [L];rw [back]
 have same(y:Y)(hy:y∈B):L (Z₀ y)=L (Z₀ b):=by
   let get:=fun (f:E→ℝ)(fs:ContDiffOn ℝ ∞ f W)(h:∀z∈B,∀j:Ix4,j=2∨j=3→chartPartial f (Z₀ z) j=0)=>
      the_signed_two_plane_zero_rows_of_a_material_scalar_on_a_real_angular_disk_make_its_trace_constant_on_that_whole_disk f b a ap W wo fs foot h y hy
   exact Prod.ext (get E₀ (contDiff_fst.comp_contDiffOn lSmooth) (fun z hz j hj=>(costs z hz j hj).1)) (Prod.ext
      (get B₀ (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn lSmooth)) (fun z hz j hj=>(costs z hz j hj).2.1))
      (get Ψ (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn lSmooth)) (fun z hz j hj=>(costs z hz j hj).2.2)))
 have hi:i∈e.source:=mem_chart_source Y i
 have hN:∀ᶠ z in 𝓝 i,e z∈B:=e.continuousAt hi (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self ap))
 filter_upwards [hN,e.open_source.mem_nhds hi] with z hz sz
 have eq:=same (e z) hz
 rw [val,val,e.left_inv sz,show e.symm b=i from e.left_inv hi] at eq
 exact eq
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.on_a_nonrotating_original_horizon_the_three_signed_true_ADM_potentials_have_one_actual_constant_trace_on_its_entire_original_angular_body
