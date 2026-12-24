import C30RSeatEndsOnEitherWholeOpenInvariantOrdinaryBandOfTheOriginalMixedFiniteComponentTheActualStationaryPeriodHasLocallyConstantPhysicalAffineDilationWithoutMaterialBifurcationOriginsR5
import C30RSeatEndsGaugeRead
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The affine period is an actual number on this whole genuine component,
not a price supplied on each local Gaussian chart. Contracting the normal
at the starting event by an observer gauge does not change its return gain. -/
theorem the_true_return_of_an_actual_connected_ordinary_marked_component_has_one_real_logarithmic_rate_in_every_positive_observer_reading_of_the_same_physical_period
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
 (c:edgeComponents R.sectionSet)(up:Bool)(ord:∀x∈c.val,x.val.point∈(if up then H.Hplus else H.Hminus))
 (p:ℝ)(positive:0<p)(fix:∀x∈c.val,F p x=x):
 ∃κ:ℝ,∀y:↥c.val,∀d:ℝ,0<d→∀a:ℝ×ℝ,
   let z:=phaseScale d (k y.val).2
   ActualAffineRead H z (H.stationaryPhase (orientedStationaryTime up p) z) a →
   a.2⁻¹=Real.exp (κ*p):=by
 classical
 obtain ⟨l,cl⟩:=c.property
 obtain ⟨oc,_,cn⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
 have cO:IsClopen c.val:=cl ▸ oc
 have cC:IsConnected c.val:=cl ▸ cn.1
 letI :ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp cC
 have inv(s:ℝ)(x:edgeOf R.sectionSet)(hx:x∈c.val):F s x∈c.val:=by
  have fc:Continuous (fun t:ℝ=>F t x):=dyn.motion.comp (continuous_id.prodMk continuous_const)
  exact cO.connectedComponent_subset hx ((isPreconnected_range fc).subset_connectedComponent ⟨0,dyn.zero x⟩ ⟨s,rfl⟩)
 obtain ⟨gain,lc,pos,read⟩:=the_same_true_period_on_an_open_invariant_ordinary_sign_band_of_the_original_mixed_finite_section_has_a_locally_constant_affine_return_multiplier_in_every_actual_intrinsic_normalization R dyn up c.val cO.isOpen inv ord p positive fix
 obtain ⟨v,vc⟩:=cC.nonempty
 let base:↥c.val:=⟨v,vc⟩
 refine ⟨Real.log (gain base)/p,?_⟩
 intro y d dp a z reading
 have sc:H.stationaryPhase (orientedStationaryTime up p) z=phaseScale d (H.stationaryPhase (orientedStationaryTime up p) (k y.val).2):=by
  obtain ⟨_,lin,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  exact lin _ _ _
 have spin:∀x:M×SpaceTimeModel,phaseScale d⁻¹ (phaseScale d x)=x:=by
  intro x
  exact Prod.ext rfl (by change d⁻¹ • (d • x.2)=x.2;rw [smul_smul,inv_mul_cancel₀ dp.ne',one_smul])
 rw [sc] at reading
 have raw:=independently_positive_scaling_both_original_phases_transports_the_exact_physical_affine_reading H reading (inv_pos.mpr dp) (inv_pos.mpr dp)
 change ActualAffineRead H (phaseScale d⁻¹ (phaseScale d (k y.val).2)) (phaseScale d⁻¹ (phaseScale d (H.stationaryPhase (orientedStationaryTime up p) (k y.val).2))) _ at raw
 rw [spin,spin] at raw
 have g:=read y _ raw
 have same:gain y=gain base:=lc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ y) (mem_univ base)
 change gain y=(d⁻¹*a.2/d⁻¹)⁻¹ at g
 have x:d⁻¹*a.2/d⁻¹=a.2:=by field_simp [dp.ne']
 rw [x,same] at g
 rw [div_mul_cancel₀ _ positive.ne',Real.exp_log (pos base)]
 exact g.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_return_of_an_actual_connected_ordinary_marked_component_has_one_real_logarithmic_rate_in_every_positive_observer_reading_of_the_same_physical_period
