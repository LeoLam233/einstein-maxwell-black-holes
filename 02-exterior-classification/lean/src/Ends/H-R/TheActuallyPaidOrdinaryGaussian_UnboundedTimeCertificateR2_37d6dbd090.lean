import C30RSeatEndsTheSameActualNormalizedOrdinaryHorizonAndItsCountedClockPayBothPhysicalPowerBarriersAndAllFirstDerivativesOfTheirOwnInstalledSharpSwitchWithoutAnyPrescribedAxisDataR2
import C30RSeatEndsTheThreePotentialCoefficientsOfAnInstalledParametricEndCapAreExactlyTheLimitsOnItsOriginalClockZeroSectionThroughPhysicalNormalTimeEvenWhenThatTimeDivergesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
set_option backward.isDefEq.respectTransparency false
private theorem actualMeasuredGaussianAxisKeepsAUniformPhysicalTrace
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val](up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)(period:∃s>0,∀x∈c.val,F s x=x):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃tr:↥c.val→ℝ×ℝ×ℝ,∃A:∀i:↥c.val,ActualNativeGaussianFermiWriter H J κ T i,
 ∃B:∀i,OriginalCountedSignedSharpOrdinaryRoom Qe adm (A i),ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
 (∀a>0,∃d>0,∀r∈Ioo (0:ℝ) d,∀v y,let z:=J r (v,y); dist (adm.electric z,adm.magnetic z,adm.twist z) (tr y)<a) ∧
 ∀i,let z:=nativeArmOriginalCenter i;let a:=chartAt Ω i
  tr i=((B i).electric z,(B i).magnetic z,(B i).twist z) ∧ physicalSharpArmAxis ((B i).vel z)=orientedStationaryTime up 1 • deriv (fun s:ℝ=>a (D.P.eval s i)) 0:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J
 obtain ⟨tr,ts,invar,price⟩:=the_original_pure_gaussian_rim_of_either_nonnegative_gravity_has_one_smooth_angular_potential_triple_with_a_genuine_uniform_original_event_limit_without_any_affine_time_bound adm R F c D up T κ ch u V N model period
 choose A B smooth act using the_same_normalized_ordinary_positive_end_owns_a_signed_canonical_atlas_preserving_the_continuous_three_original_ADM_traces_and_the_actual_stationary_generator_on_its_very_same_rooms adm Qe qa qb qψ R c up T tp D ch u V N κ kp model
 refine ⟨tr,A,B,ts,invar,price,?_⟩
 intro i z θ
 have iz:z∈(B i).O:=by
   have it:=(B i).cast_foot i (B i).center
   have footEq:z=c30rTod5LiftArmScreen (θ i):=by
     ext n;fin_cases n <;>simp [z,θ,nativeArmOriginalCenter,c30rTod5LiftArmScreen,eAxis]
   rw [footEq]
   simpa only [zero_smul,add_zero] using (B i).inside _ it 0 ⟨le_rfl,(B i).pos.le⟩
 have same:=the_true_signed_potentials_on_the_real_positive_wedge_have_the_unique_original_angular_trace_at_the_axis_using_uniformity_in_the_original_affine_time adm J κ kp i tr price (B i).O (B i).O.isOpen iz (fun p:E=>((B i).electric p,(B i).magnetic p,(B i).twist p)) (smooth i)
   (fun q h a b=>let p:=(B i).native q h a b;Prod.ext p.2.1 (Prod.ext p.2.2.1 p.2.2.2))
 refine ⟨same.symm,?_⟩
 rw [act i]
 exact the_genuine_original_ordinary_stationary_Killing_generator_has_exactly_its_signed_angular_velocity_at_the_true_foot_of_the_unchanged_Gaussian_Rindler_reader H J up κ kp.ne' D.P model.2.2.2.2.2.2.2.2.1 i

private theorem actualPositiveOrdinarySignedScreenRetainsTheExactUniformTriplet
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val](up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)(period:∃s>0,∀x∈c.val,F s x=x):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃tr:↥c.val→ℝ×ℝ×ℝ,∃A:∀i:↥c.val,ActualNativeGaussianFermiWriter H J κ T i,
 ∃B:∀i,OriginalCountedSignedSharpOrdinaryRoom Qe adm (A i),ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
 (∀a>0,∃d>0,∀r∈Ioo (0:ℝ) d,∀v y,let z:=J r (v,y); dist (adm.electric z,adm.magnetic z,adm.twist z) (tr y)<a) ∧
 ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val,X.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V →
 ∀k:↥c.val,∀m∈(chartAt Ω k).target,
 let a:=chartAt Ω k;let y:=a.symm m;let b:=chartAt Ω y;let L:=fderiv ℝ (b∘a.symm) m
 let z₀:=c30rTod5LiftArmScreen (b y);let g₀:=c30rTod5GenuineMixedLimitingAngularGram (A y).G (b y)
 let γ:=c30rTod5LiteralAngularGramWrittenIn X.γ a m
 let v:=orientedStationaryTime up 1 • deriv (fun t:ℝ=>a (D.P.eval t y)) 0
 tr y=((B y).electric z₀,(B y).magnetic z₀,(B y).twist z₀) ∧
 (∀u w:Ω,γ u w=g₀ (L u) (L w)) ∧ L v=physicalSharpArmAxis ((B y).vel z₀):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J
 obtain ⟨tr,A,B,ts,ti,price,fields⟩:=actualMeasuredGaussianAxisKeepsAUniformPhysicalTrace adm Qe qa qb qψ R c up T tp D ch u V N κ kp model period
 refine ⟨tr,A,B,ts,ti,price,?_⟩
 intro X γeq k m hm a y b L z₀ g₀ γ v
 obtain ⟨O,oo,oc,ot,δ,dp,arm,jets,_⟩:=model.1 y
 have zero(w:ℝ×↥c.val):J 0 w=V w:=by
   change Q.actualExpBase (V w,(0:ℝ) • N w)=V w
   rw [zero_smul];exact congrArg Prod.fst (Q.actualExpPhase_zero_launch (V w))
 have vs:ContMDiff (RModel.prod PC) STModel ∞ V:=model.2.2.2.2.2.2.2.2.2.1
 have slots:=the_true_angular_four_tensor_slots_of_an_actual_completed_ordinary_Gaussian_room_at_its_native_center_are_exactly_the_same_original_screen_installed_in_the_cap V J κ T (orientedStationaryTime up T) δ kp tp dp y (A y) X γeq zero vs O oo oc ot arm jets
 have own:g₀=c30rTod5LiteralAngularGramWrittenIn X.γ b (b y):=the_original_four_angular_entries_of_one_signed_Gaussian_screen_determine_its_whole_measured_angular_bilinear_form_at_the_very_same_native_center y κ (A y).G _ slots
 have xy:=the_same_two_true_ordinary_angular_charts_transport_both_legs_of_the_native_screen_and_the_exact_original_stationary_velocity_by_their_joint_coordinate_derivative X.γ D.P model.2.2.2.2.2.2.2.2.1 (orientedStationaryTime up 1) k m hm
 have zEq:z₀=nativeArmOriginalCenter y:=by
   ext n;fin_cases n <;>simp [z₀,b,nativeArmOriginalCenter,c30rTod5LiftArmScreen,eAxis]
 rw [zEq]
 refine ⟨(fields y).1,?_,xy.2.trans (fields y).2.symm⟩
 intro u w;rw [own];exact xy.1 u w

theorem the_genuine_ordinary_positive_Gaussian_physical_switch_uses_the_given_unique_three_potentials_of_its_own_signed_cap_for_the_full_raw_and_installed_power_and_jet
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val](up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)(period:∃s>0,∀x∈c.val,F s x=x):
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let Q:=if up then H else H.horizonTimeReverse
 let J₀:=fun(r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 let σ:=orientedStationaryTime up 1
 let C:=fun i:edgeComponents R.sectionSet=>↥i.val
 let I:=Option (edgeComponents R.sectionSet)
 let Angle:=C30RTod5SharpRimAngle C
 ∀(tr:↥c.val→ℝ×ℝ×ℝ)(cut:ℝ→↥c.val→M)(start:ℝ),
 (∀s>start,∀y,cut s y=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y)) →
 (∀y,Tendsto (fun s:ℝ=>let p:=cut s y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y))) →
 ∃B:∀y:↥c.val,ActualNativeGaussianFermiWriter H J₀ κ T y,∃η>0,
 ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
 (∀a>0,∃d>0,∀r∈Ioo (0:ℝ) d,∀v y,let z:=J₀ r (v,y); dist (adm.electric z,adm.magnetic z,adm.twist z) (tr y)<a) ∧
 ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val,X.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V →
 ∀k:↥c.val,let a:=chartAt Ω k;let scr:=c30rTod5LiteralAngularGramWrittenIn X.γ a
 let speed:=fun n:Ω=>σ • deriv (fun t:ℝ=>a (D.P.eval t (a.symm n))) 0
 ∃room:Set Ω,IsOpen room ∧ a k∈room ∧
 ∀K:Set Ω,IsCompact K→K⊆room→∀[fi:Fintype I],
 ∀(book:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) C)(j₀:↥c.val)(l:ℝ),
 (∀s>l,∀y,(adm.product (0,(book.log (some c)).symm (s,y))).val=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))→
 ∀(b p:ℝ),0<b→0<p→p<1→∀Z:Set E,IsCompact Z→(∀z∈Z,z 1∈Icc (1/2:ℝ) 1 ∧ (z 2,z 3)=(0:Ω))→
 let j:Σ i:I,Angle i:=⟨some c,j₀⟩
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=ch
 letI:IsManifold PC ∞ (C30RTod5SharpRimAngle C j.1):=model.2.1
 let γ:=fun (y:↥c.val) (v w:Ω)=>X.γ y v w
 ActualInstalledOrdinaryPhysicalPowerPriceOnBothClosedSwitches adm Qe book.log book.angle j k J₀ κ σ l η D.P T B γ tr scr speed K b p Z ∧
 ActualInstalledOrdinaryPhysicalFirstJetPriceOnBothClosedSwitches adm Qe book.log book.angle j k J₀ κ σ l η D.P T B γ tr scr speed K Z:=by
 classical
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 intro Q J₀ σ C I Angle tr cut start event₀ saved
 obtain ⟨tr₀,B,W,sm,ti,price,fixed⟩:=actualPositiveOrdinarySignedScreenRetainsTheExactUniformTriplet adm Qe qa qb qψ R c up T tp D ch u V N κ kp model period
 have eq:tr₀=tr:=the_registered_potential_trace_on_the_actual_ordinary_clock_zero_section_is_the_uniform_Gaussian_trace_without_any_affine_time_bound J₀ (fun z:M=>(adm.electric z,adm.magnetic z,adm.twist z)) κ kp tr₀ tr price cut start event₀ saved
 subst tr₀
 have fullModel:=model
 obtain ⟨_,_,_,_,_,_,_,_,ps,_,_,_,_,_,_,_,_,_,η,ηp,move⟩:=fullModel
 have σg:σ^2=1:=by cases up <;>norm_num [σ,orientedStationaryTime]
 have flight(r:ℝ)(hr:r∈Ioo (0:ℝ) η)(v:ℝ×↥c.val)(t:ℝ):
   H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,D.P.eval (σ*t) v.2):=by
   have atR:r∈Ioo (-η) η:=⟨(neg_lt_zero.mpr ηp).trans hr.1,hr.2⟩
   have id:orientedStationaryTime up (σ*t)=t:=by cases up <;>simp [σ,orientedStationaryTime]
   exact (congrArg (fun t₁=>H.flow.eval t₁ (J₀ r v)) id.symm).trans (((move r atR v).2.1 (σ*t)).symm)
 refine ⟨B,η,ηp,sm,ti,price,?_⟩
 intro X γeq k a scr speed
 let room:=a.target∩a.symm ⁻¹' (W k).near
 have op:IsOpen room:=a.continuousOn_symm.isOpen_inter_preimage a.open_target (W k).open_near
 have ink:k∈a.source:=mem_chart_source Ω k
 have center:a k∈room:=by
   refine ⟨a.map_source ink,?_⟩
   change a.symm (a k)∈(W k).near
   rw [a.left_inv ink]
   exact (W k).center
 refine ⟨room,op,center,?_⟩
 intro K kc kr fi book j₀ l event b p bp pp pl Z zc zw j
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=ch
 letI:IsManifold PC ∞ (C30RTod5SharpRimAngle C j.1):=model.2.1
 intro γ
 have isom(t:ℝ)(y:↥c.val)(v w:Ω):γ (D.P.eval t y) (mfderiv PC PC (D.P.eval t) y v) (mfderiv PC PC (D.P.eval t) y w)=γ y v w:=by
   change X.γ _ _ _=X.γ _ _ _
   rw [γeq]
   exact the_screen_of_the_actual_normalized_ordinary_Gaussian_model_is_preserved_at_every_time_by_its_own_stationary_action_without_a_separate_angular_isometry_assumption R c up T D ch u V N κ model t y v w
 have gram(n:Ω)(_hn:n∈room):(∀v w:Ω,scr n v w=γ (a.symm n) (mfderiv PC PC a.symm n v) (mfderiv PC PC a.symm n w)) ∧
   (∀v w:Ω,scr n v w=scr n w v) ∧ speed n=σ • deriv (fun t:ℝ=>a (D.P.eval t (a.symm n))) 0:=
     ⟨(fun _ _=>rfl),(fun v w=>(X.positive (a.symm n)).2.1 _ _),rfl⟩
 have foot:=fun (n:Ω) (hn:n∈room)=>fixed X γeq k n hn.1
 exact ⟨the_actual_positive_ordinary_Gaussian_end_pays_both_power_barrier_curvatures_and_pressures_on_the_installed_physical_double_in_its_own_signed_time_and_genuine_unequal_normal_units adm Qe book.log book.angle j k J₀ κ σ l η kp σg D.P ps flight event T B W γ tr isom ti scr speed room K op kc kr (fun _ h=>h) foot gram b p bp pp pl Z zc zw,
   the_true_installed_ordinary_Gaussian_switch_pays_its_uniform_complete_first_jet_error_to_its_registered_moving_axis_cap_in_both_actual_time_orientations adm Qe book.log book.angle j k J₀ κ σ l η kp σg D.P ps flight event T B W γ tr isom ti scr speed room K op kc kr (fun _ h=>h) foot gram Z zc zw⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_ordinary_positive_Gaussian_physical_switch_uses_the_given_unique_three_potentials_of_its_own_signed_cap_for_the_full_raw_and_installed_power_and_jet
