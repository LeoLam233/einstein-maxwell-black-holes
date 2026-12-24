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

private theorem restrictFlat {S V:Set E}{n:ℕ}{f:E→ℝ}(h:gncActualTimeFlatOrder S n f)(sub:V⊆S):gncActualTimeFlatOrder V n f:=
 ⟨h.1.mono sub,fun x hx=>h.2 x (sub hx)⟩

/-- In the original normalized material arm, start from the very same signed
triple of physical primitives, not three independent covectors or free boundary
data. Its genuine scaled words converge uniformly for all affine times. -/
theorem every_signed_periodic_representative_of_the_same_three_physical_ADM_potentials_on_one_counted_ordinary_end_has_uniform_all_order_near_horizon_convergence_on_its_own_angle
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)
 (ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:ChartedSpace Y ↥c.val:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀(p δ:ℝ),0<p→0<δ→∀g:ℝ×(ℝ×↥c.val)→V₃,ContMDiff RRC 𝓘(ℝ,V₃) ∞ g→
 (∀r∈Ioo (0:ℝ) δ,∀v y,g (r,v,y)=(adm.electric (J r (v,y)),adm.magnetic (J r (v,y)),adm.twist (J r (v,y))))→
 (∀r v y,g (r,v+p,y)=g (r,v,y))→∀i:↥c.val,
 let e:=chartAt Y i;let K:=actualSingleNullCollarRead
 let L:=fun z:E=>g ((K z).1,(K z).2.1,e.symm (K z).2.2)
 ∃d>0,∃a>0,Metric.closedBall (e i) a⊆e.target ∧
 let W:=K ⁻¹' (Ioo (-d) d×ˢ((univ:Set ℝ)×ˢMetric.ball (e i) a))
 ∀ f:E→ℝ,(f=(fun z=>(L z).1) ∨ f=(fun z=>(L z).2.1) ∨ f=(fun z=>(L z).2.2))→
     ActualTrueNearHorizonWordPrice W f:=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J p δ pp dp g gs read periodic i e K L
 obtain ⟨O,oo,center,et,ε,ep,field,all,inside⟩:=model.1 i
 let b:=e i
 obtain ⟨a,ap,ball⟩:=Metric.isOpen_iff.mp oo b center
 let β:E→L[ℝ]Y:=(axisRead 2).prod (axisRead 3)
 let X:=fun z:ℝ×(ℝ×Y)=>J z.1 (z.2.1,e.symm z.2.2)
 let Z:=X∘K
 let Ω:=K ⁻¹' (Ioo (-ε) ε×ˢ((univ:Set ℝ)×ˢO))
 have tube:=field.1
 obtain ⟨_,_,_,reg,_,_,_,_,_,_⟩:=tube
 obtain ⟨_,_,_,_,_,_,_,_,ps,_,_,_,_,_,_,_,_,half,_⟩:=model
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
 have samePeriod(z:E):L (z+p • eAxis 0)=L z:=by
   change g ((K _).1,(K _).2.1,e.symm (K _).2.2)=_;rw [move];exact periodic _ _ _
 have eP(z:E)(_ :z∈W):E₀ (z+p • eAxis 0)=E₀ z:=congrArg Prod.fst (samePeriod z)
 have bP(z:E)(_ :z∈W):B₀ (z+p • eAxis 0)=B₀ z:=congrArg (fun z:V₃=>z.2.1) (samePeriod z)
 have wP(z:E)(_ :z∈W):Ψ (z+p • eAxis 0)=Ψ z:=congrArg (fun z:V₃=>z.2.2) (samePeriod z)
 have jets:=the_same_true_positive_gaussian_end_pays_all_time_flat_orders_of_its_three_actual_stationary_potentials_without_a_separate_Hodge_or_derivative_read
    adm Z W U wo uo uw uc un sm live face tm G em Yf (ys.mono (fun _ hz=>tang _ hz))
    (fun z hz=>det z (big hz)) (fun _ hx=>met (big (uw hx))) (fun _ _=>rfl) ytrue
    (fun n i j=>restrictFlat (flat n i j).1 big) (fun n i j=>restrictFlat (flat n i j).2 big)
    (fun n i=>restrictFlat (yf n i) (fun z hz=>tang z hz)) p pp E₀ B₀ Ψ
    (contDiff_fst.comp_contDiffOn lSmooth) (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn lSmooth))
    (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn lSmooth))
    (fun x hx=>congrArg Prod.fst (lread x hx)) (fun x hx=>congrArg (fun z:V₃=>z.2.1) (lread x hx))
    (fun x hx=>congrArg (fun z:V₃=>z.2.2) (lread x hx)) (fun z hz _=>eP z hz) (fun z hz _=>bP z hz) (fun z hz _=>wP z hz)
 obtain ⟨d,dp',a',ap',ab,_bound,price⟩:=the_actual_signed_material_Gaussian_end_itself_has_one_smaller_angular_disk_with_uniform_periodic_bounds_and_linear_near_horizon_convergence_of_every_native_word_at_all_real_times
   w p wp pp B Metric.isOpen_ball b (Metric.mem_ball_self ap)
 refine ⟨d,dp',a',ap',fun z hz=>et (ball (ab hz)),?_⟩
 intro W₁ φ h
 rcases h with rfl|rfl|rfl
 · exact price E₀ (jets 0).1.1 eP (fun n=>(jets n).1)
 · exact price B₀ (jets 0).2.1.1 bP (fun n=>(jets n).2.1)
 · exact price Ψ (jets 0).2.2.1 wP (fun n=>(jets n).2.2)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_signed_periodic_representative_of_the_same_three_physical_ADM_potentials_on_one_counted_ordinary_end_has_uniform_all_order_near_horizon_convergence_on_its_own_angle
