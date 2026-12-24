import TOD6_OTHER_END_ACTUAL_THE_GENUINE_FIRST_EXPONENTIAL_AND_ITS_OWN_PARALLEL_NULL_INITIAL_VELOCITY_HAVE_A_JOINTLY_SMOOTH_ORIGINAL_CHART_READING_TO_EVERY_ORDER_AT_ONCE
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The same physical `actualExpBase` is smooth at every phase of this
one open set, not merely to every separate order at the central
zero launch.  The augmented spray is used only to obtain the original
unit-time trajectories and identify the genuine phase. -/
theorem the_actual_original_exponential_is_written_by_one_jointly_smooth_map_on_an_open_set_of_real_phases_containing_each_zero_launch
 (H:ClassificationInput (M:=M) (S:=S))(p:M)(x:SpaceTimeModel)
 (hx:x∈(extChartAt STModel p).target):
 let e:=extChartAt STModel p
 ∃U:Set GeodesicState,IsOpen U ∧ (x,0)∈U ∧
 ∃F:GeodesicState→SpaceTimeModel,∀z∈U,z.1∈e.target ∧ F z∈e.target ∧
   H.actualExpBase (phaseOut p z)=e.symm (F z) ∧ ContDiffAt ℝ ∞ F z:=by
 intro e
 let inc:GeodesicState→GeneratorTransportState:=fun z=>(z,(0:SpaceTimeModel))
 have ins:ContDiff ℝ ∞ inc:=contDiff_id.prodMk contDiff_const
 obtain ⟨V,vo,cv,E,reg,_,arcs⟩:=generator_augmented_actual_unit_endpoint_smooth H.g H.g_smooth H.lorentz p hx (0:SpaceTimeModel)
 let U:=inc ⁻¹' V
 let F:=fun z:GeodesicState=>(E (inc z)).1.1
 refine ⟨U,vo.preimage ins.continuous,cv,F,?_⟩
 intro z hz
 obtain ⟨c,h₀,h₁,hD⟩:=arcs (inc z) hz
 have flight:H.GeneratorTransportFlight (generatorTransportOut p (inc z)) (generatorTransportOut p (E (inc z))):=
   ⟨generatorTransportOut p∘c,congrArg _ h₀,congrArg _ h₁,fun s hs=>H.generator_transportAt_of_true_written p (hD s hs).1 (hD s hs).2⟩
 have can:=H.generatorActualTransportEnd_eq flight
 have same:=H.generatorActualTransportEnd_preserves_actual_geodesic_phase ⟨_,flight⟩
 rw [can] at same
 have eq:=congrArg Prod.fst same
 have zt:z.1∈e.target:=by
   have j:=(hD 0 (by norm_num)).1
   rw [h₀] at j;exact j
 have ft:F z∈e.target:=by
   have j:=(hD 1 (by norm_num)).1
   rw [h₁] at j;exact j
 exact ⟨zt,ft,eq.symm,((reg (inc z) hz).comp z ins.contDiffAt).fst.fst⟩

/-- Use any genuine smooth family of physical launch phases entering
the displayed open set; the velocity need not vanish at the evaluation
point.  The conclusion is intrinsic on the original spacetime. -/
theorem a_family_of_original_launches_in_that_single_regular_phase_room_is_smooth_at_every_entered_positive_point
 {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]{Y:Type*}[TopologicalSpace Y][ChartedSpace V Y]
 (H:ClassificationInput (M:=M) (S:=S))(p:M)(z:Y)(q:Y→M×SpaceTimeModel)
 (U:Set GeodesicState)(uo:IsOpen U)(F:GeodesicState→SpaceTimeModel)
 (law:∀v∈U,v.1∈(extChartAt STModel p).target ∧ F v∈(extChartAt STModel p).target ∧ H.actualExpBase (phaseOut p v)=(extChartAt STModel p).symm (F v) ∧ ContDiffAt ℝ ∞ F v)
 (ent:phaseIn p (q z)∈U)(src:∀ᶠ t in 𝓝 z,(q t).1∈(extChartAt STModel p).source)
 (reg:ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,GeodesicState) ∞ (phaseIn p ∘ q) z):
 ContMDiffAt 𝓘(ℝ,V) STModel ∞ (H.actualExpBase∘q) z:=by
 let e:=extChartAt STModel p
 let i:=phaseIn p ∘ q
 have r:=law (i z) ent
 have g:ContMDiffAt 𝓘(ℝ,GeodesicState) STModel ∞ F (i z):=contMDiffAt_iff_contDiffAt.mpr r.2.2.2
 have b:ContMDiffAt STModel STModel ∞ e.symm (F (i z)):=by
   exact (contMDiffOn_extChartAt_symm (I:=STModel) (x:=p)).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds r.2.1)
 have whole:ContMDiffAt 𝓘(ℝ,V) STModel ∞ (e.symm∘(F∘i)) z:=b.comp z (g.comp z reg)
 apply whole.congr_of_eventuallyEq
 filter_upwards [src, reg.continuousAt.preimage_mem_nhds (uo.mem_nhds ent)] with t ht ut
 change H.actualExpBase (q t)=e.symm (F (i t))
 have eq:phaseOut p (i t)=q t:=phaseOut_in p ht
 exact (congrArg H.actualExpBase eq).symm.trans (law (i t) ut).2.2.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_original_exponential_is_written_by_one_jointly_smooth_map_on_an_open_set_of_real_phases_containing_each_zero_launch
#print axioms EMClassification.C30RSeatEnds.a_family_of_original_launches_in_that_single_regular_phase_room_is_smooth_at_every_entered_positive_point
