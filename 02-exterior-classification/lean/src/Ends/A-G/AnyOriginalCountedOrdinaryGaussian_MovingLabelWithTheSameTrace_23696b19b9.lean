import C30RSeatEndsOnTheSameOrdinaryPhysicalEndTheOriginalElectricMagneticAndErnstTwistTracesAreConstantAlongTheTrueGaussianGeneratorsAndStationaryUnderTheirOwnAngularActionR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "PC" => 𝓘(ℝ,Ω)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)

/-- The affine height may tend to either infinity, without any rate.
The common compact period and the actual compact angular label body
give convergence of the three potentials to their own sheet. -/
theorem the_actual_continuous_periodic_signed_material_potentials_approach_their_own_original_trace_uniformly_over_all_affine_times_and_the_entire_compact_angle
    {C:Type*}[TopologicalSpace C][CompactSpace C](f:ℝ×(ℝ×C)→V₃)(sm:Continuous f)
    (p:ℝ)(hp:0<p)(per:∀r v y,f (r,v+p,y)=f (r,v,y))(gen:∀v y,f (0,v,y)=f (0,0,y)):
    ∀a>0,∃d>0,∀r:ℝ,|r|<d→∀v y,dist (f (r,v,y)) (f (0,0,y))<a:=by
  intro a ha
  let D:Set (ℝ×(ℝ×C)):= {z|dist (f z) (f (0,0,z.2.2))<a}
  have f0:Continuous (fun z:ℝ×(ℝ×C)=>f (0,0,z.2.2)):=sm.comp
    (continuous_const.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  have op:IsOpen D:=isOpen_lt (sm.dist f0) continuous_const
  have contain:({(0:ℝ)}:Set ℝ)×ˢ(Icc (0:ℝ) p×ˢ(univ:Set C))⊆D:=by
    rintro ⟨r,v,y⟩ ⟨hr,_⟩
    obtain rfl:r=0:=hr
    change dist (f (0,v,y)) (f (0,0,y))<a
    simpa only [gen,dist_self] using ha
  obtain ⟨U,V,uo,_,h0,hV,all⟩:=generalized_tube_lemma isCompact_singleton (isCompact_Icc.prod isCompact_univ) op contain
  obtain ⟨d,dp,room⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (h0 (mem_singleton _)))
  refine ⟨d,dp,?_⟩
  intro r hr t y
  have pp:Periodic (fun v:ℝ=>f (r,v,y)) p:=fun v=>per r v y
  obtain ⟨v,hv,same⟩:=pp.exists_mem_Ico₀ hp t
  have ur:r∈U:=room (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hr)
  have win:(r,v,y)∈D:=all ⟨ur,hV ⟨⟨hv.1,hv.2.le⟩,mem_univ y⟩⟩
  change f (r,t,y)=f (r,v,y) at same
  rw [same];exact win

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- The actual original receipt owns the smooth scalar fields on this
particular angular body. Uniform convergence here is simultaneous for
all heights and all material marks, including those at changing angle. -/
theorem the_original_pure_gaussian_rim_of_either_nonnegative_gravity_has_one_smooth_angular_potential_triple_with_a_genuine_uniform_original_event_limit_without_any_affine_time_bound
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val](D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)
 (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)
 (period:∃s>0,∀x∈c.val,F s x=x):
 letI:ChartedSpace Ω ↥c.val:=ch
 let H':=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>H'.actualExpBase (V w,r • N w)
 ∃tr:↥c.val→V₃,ContMDiff PC 𝓘(ℝ,V₃) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
   ∀a>0,∃d>0,∀r∈Ioo (0:ℝ) d,∀v y,let z:=J r (v,y)
      dist (adm.electric z,adm.magnetic z,adm.twist z) (tr y)<a:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro H' J
 obtain ⟨p,pp,δ,dp,f,fs,read,per,_,gen,act⟩:=
   the_same_three_literal_ADM_potentials_on_one_original_counted_gaussian_end_have_uniform_all_order_prices_and_a_true_stationary_angular_trace_on_their_original_complete_zero_sheet adm R F c D up T κ ch u V N model period
 let tr:=fun y:↥c.val=>f (0,0,y)
 have insert:ContMDiff PC RRC ∞ (fun y:↥c.val=>((0:ℝ),((0:ℝ),y))) :=
   contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)
 refine ⟨tr,fs.comp insert,act,?_⟩
 intro a ha
 obtain ⟨h,hp,est⟩:=the_actual_continuous_periodic_signed_material_potentials_approach_their_own_original_trace_uniformly_over_all_affine_times_and_the_entire_compact_angle f fs.continuous p pp per gen a ha
 refine ⟨min h δ,lt_min hp dp,?_⟩
 intro r hr v y z
 have pay:=est r (by rw [abs_of_pos hr.1];exact hr.2.trans_le (min_le_left _ _)) v y
 rw [read r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ v y] at pay
 exact pay

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_pure_gaussian_rim_of_either_nonnegative_gravity_has_one_smooth_angular_potential_triple_with_a_genuine_uniform_original_event_limit_without_any_affine_time_bound
