import C30RSeatEndsEveryActuallyCountedNormalizedPositiveOrdinaryEndIdentifiesAllItsOriginalSignedAxisDataWithTheSameMeasuredPhysicalCapThroughEveryReceivingAngleWithoutSupplyingAnyTransformedCoefficientR2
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
theorem c30rTod6_the_three_potentials_already_measured_on_the_same_true_clock_zero_events_are_the_uniform_affine_time_limit_and_the_actual_signed_ordinary_foot_on_every_receiving_chart
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val](up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)(period:∃s>0,∀x∈c.val,F s x=x):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)

 ∀(Jz:ℝ→↥c.val→M)(cut:ℝ)(tr:↥c.val→ℝ×ℝ×ℝ),
 (∀s>cut,∀y,Jz s y=J ((κ/2)*(Real.exp (-s))^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))→
 (∀y,Tendsto (fun s:ℝ=>let z:=Jz s y; (Qe.a z,Qe.b z,Qe.ψ z)) atTop (𝓝 (tr y)))→
 (∀a>0,∃d>0,∀r∈Ioo (0:ℝ) d,∀v y,let z:=J r (v,y)
        dist (adm.electric z,adm.magnetic z,adm.twist z) (tr y)<a) ∧
 ∃A:∀i:↥c.val,ActualNativeGaussianFermiWriter H J κ T i,
 ∃B:∀i,OriginalCountedSignedSharpOrdinaryRoom Qe adm (A i),ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
 ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val,X.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V →
 ∀k:↥c.val,∀m∈(chartAt Ω k).target,
 let a:=chartAt Ω k;let y:=a.symm m;let b:=chartAt Ω y;let L:=fderiv ℝ (b∘a.symm) m
 let z₀:=c30rTod5LiftArmScreen (b y);let g₀:=c30rTod5GenuineMixedLimitingAngularGram (A y).G (b y)
 let γ:=c30rTod5LiteralAngularGramWrittenIn X.γ a m
 let v:=orientedStationaryTime up 1 • deriv (fun t:ℝ=>a (D.P.eval t y)) 0
 tr y=((B y).electric z₀,(B y).magnetic z₀,(B y).twist z₀) ∧
 (∀u w:Ω,γ u w=g₀ (L u) (L w)) ∧ L v=physicalSharpArmAxis ((B y).vel z₀):=by
 classical
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J Jz cut tr event given
 obtain ⟨f,ts,ti,hf⟩:=the_original_pure_gaussian_rim_of_either_nonnegative_gravity_has_one_smooth_angular_potential_triple_with_a_genuine_uniform_original_event_limit_without_any_affine_time_bound adm R F c D up T κ ch u V N model period
 have sm:Tendsto (fun s:ℝ=>(κ/2)*(Real.exp (-s))^2) atTop (𝓝 (0:ℝ)):=by
   have exp0:Tendsto (fun s:ℝ=>Real.exp (-s)) atTop (𝓝 (0:ℝ)):=by
     apply Metric.tendsto_nhds.mpr
     intro ε he
     filter_upwards [eventually_gt_atTop (-Real.log ε)] with s hs
     rw [Real.dist_eq,sub_zero,abs_of_pos (Real.exp_pos _)]
     exact (Real.exp_lt_exp.mpr (by linarith : -s<Real.log ε)).trans_eq (Real.exp_log he)
   simpa only [zero_pow (by decide : 2≠0),mul_zero] using
      (tendsto_const_nhds (x:=κ/2)).mul (exp0.pow 2)
 have unique:tr=f:=by
   ext y : 1
   apply tendsto_nhds_unique (given y)
   apply Metric.tendsto_nhds.mpr
   intro ε hε
   obtain ⟨d,dp,thin⟩:=hf ε hε
   filter_upwards [eventually_gt_atTop cut,sm (gt_mem_nhds dp)] with s above below
   simp only [event s above y,←qa,←qb,←qψ]
   exact thin _ ⟨mul_pos (by positivity) (sq_pos_of_pos (Real.exp_pos _)),below⟩ _ y
 subst f
 refine ⟨hf,?_⟩
 choose A B smooth act using the_same_normalized_ordinary_positive_end_owns_a_signed_canonical_atlas_preserving_the_continuous_three_original_ADM_traces_and_the_actual_stationary_generator_on_its_very_same_rooms adm Qe qa qb qψ R c up T tp D ch u V N κ kp model
 have fields:∀i,let z:=nativeArmOriginalCenter i;let a₀:=chartAt Ω i
     tr i=((B i).electric z,(B i).magnetic z,(B i).twist z) ∧ physicalSharpArmAxis ((B i).vel z)=orientedStationaryTime up 1 • deriv (fun s:ℝ=>a₀ (D.P.eval s i)) 0:=by
   intro i z θ
   have iz:z∈(B i).O:=by
     have it:=(B i).cast_foot i (B i).center
     have footEq:z=c30rTod5LiftArmScreen (θ i):=by
       ext n;fin_cases n <;>simp [z,θ,nativeArmOriginalCenter,c30rTod5LiftArmScreen,eAxis]
     rw [footEq]
     simpa only [zero_smul,add_zero] using (B i).inside _ it 0 ⟨le_rfl,(B i).pos.le⟩
   have same:=the_true_signed_potentials_on_the_real_positive_wedge_have_the_unique_original_angular_trace_at_the_axis_using_uniformity_in_the_original_affine_time adm J κ kp i tr hf (B i).O (B i).O.isOpen iz (fun p:E=>((B i).electric p,(B i).magnetic p,(B i).twist p)) (smooth i)
     (fun q h a b=>let p:=(B i).native q h a b;Prod.ext p.2.1 (Prod.ext p.2.2.1 p.2.2.2))
   refine ⟨same.symm,?_⟩
   rw [act i]
   exact the_genuine_original_ordinary_stationary_Killing_generator_has_exactly_its_signed_angular_velocity_at_the_true_foot_of_the_unchanged_Gaussian_Rindler_reader H J up κ kp.ne' D.P model.2.2.2.2.2.2.2.2.1 i
 refine ⟨A,B,ts,ti,?_⟩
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
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_three_potentials_already_measured_on_the_same_true_clock_zero_events_are_the_uniform_affine_time_limit_and_the_actual_signed_ordinary_foot_on_every_receiving_chart
