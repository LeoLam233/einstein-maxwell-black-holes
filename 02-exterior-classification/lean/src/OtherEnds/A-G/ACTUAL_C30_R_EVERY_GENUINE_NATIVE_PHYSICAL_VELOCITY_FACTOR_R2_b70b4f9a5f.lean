import TOD6_OTHER_END_ACTUAL_C30R_GENUINE_ONE_SIDED_AFFINE_GEODESIC_FROM_THE_SELECTED_CORNER_LIP_IS_READ_ON_ITS_ENTIRE_OUTGOING_PARAMETER_INTERVAL_BY_THE_ORIGINAL_MAXIMAL_AFFINE_PHASE_USING_THE_TRUE_NEGATIVE_INITIAL_VALUE_PATCH_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_CORNER_FOOT_CLOCK_HAS_A_TRUE_POSITIVE_AFFINE_REPARAMETRIZATION_WITH_BOTH_NATIVE_JETS_ON_THE_CLOSED_OUTGOING_HALF_WITHOUT_ANY_PREGEODESIC_EQUATION_ON_THE_ARTIFICIAL_NEGATIVE_SIDE_R2
import Mathlib.Analysis.Calculus.Deriv.Prod
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open ClassificationInput
attribute [local instance] actualPathCoverTopology

theorem ClassificationInput.the_physical_bifurcate_generator_with_its_true_closed_half_jet_is_read_with_the_original_initial_vector_and_positive_scale_in_the_whole_attained_outgoing_native_clock
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(x v:ℝ→SpaceTimeModel)(κ:ℝ→ℝ)(ε:ℝ)(hε:0<ε)
    (fit:∀u∈Ioo (-ε) ε,x u∈(extChartAt STModel p).target)
    (ck:ContinuousOn κ (Icc (-ε) ε))
    (dx:∀u∈Ioo (-ε) ε,HasDerivAt x (v u) u)
    (dv:∀u∈Ioo (-ε) ε,0≤u→HasDerivAt v (κ u • v u-chartGamma (coordTensor H.g p) (x u) (v u) (v u)) u):
    let z:=phaseOut p (x 0,v 0)
    ∃Φ:ℝ→ℝ,Φ 0=0 ∧ StrictMono Φ ∧ ∀u∈Ico 0 ε,
      Φ u∈H.originalCenteredAffineDomain z ∧ ∃d:ℝ,0<d ∧ H.originalCenteredAffinePhase z (Φ u)=phaseOut p (x u,d • v u):=by
  intro z
  obtain ⟨Φ,l,r,z0,mon,el,er,hl,hr,ψ,ψ0,_,right,U,u0,scale,jet⟩:=
    the_closed_outgoing_half_of_a_real_bifurcate_generator_has_a_true_affine_clock_with_both_original_jets_even_when_its_smooth_negative_extension_is_not_a_physical_geodesic (coordTensor H.g p) κ x v ε hε ck dx dv
  let B:ℝ→GeodesicState:=fun t=>(x (ψ t),U t)
  let c:=phaseOut p ∘ B
  have start:c 0=z:=by change phaseOut p (x (ψ 0),U 0)=_;rw [ψ0,u0]
  have geo(t:ℝ)(ht:t∈Ico 0 r):H.GeoAt c t:=by
    obtain ⟨_,inside,dpos,dvel⟩:=jet t ⟨hl.trans_le ht.1,ht.2⟩ ht.1
    apply ClassificationInput.geoAt_out (fit _ inside)
    have pair:=dpos.prodMk dvel
    have eq:geodesicField (coordTensor H.g p) (B t)=(U t,-chartGamma (coordTensor H.g p) (x (ψ t)) (U t) (U t)):=
      Prod.ext rfl (chartGamma_geodesic _ _ _)
    rw [eq]
    exact pair
  refine ⟨Φ,z0,mon,?_⟩
  intro u hu
  have room:u∈Ioo (-ε) ε:=⟨(neg_lt_zero.mpr hε).trans_le hu.1,hu.2⟩
  have hu':Φ u∈Ico 0 r:=by rw [← z0,er];exact ⟨mon.monotone hu.1,mon hu.2⟩
  obtain ⟨dom,agree⟩:=H.the_whole_outgoing_half_of_a_true_one_sided_affine_geodesic_agrees_with_the_maximal_original_phase_by_gluing_the_genuine_negative_metric_initial_value_solution z r hr c start geo _ hu'
  obtain ⟨a,ap,av⟩:=scale u (Ioo_subset_Icc_self room)
  refine ⟨dom,a,ap,agree.trans ?_⟩
  change phaseOut p (x (ψ (Φ u)),U (Φ u))=_
  rw [right u (Ioo_subset_Icc_self room),av]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_physical_bifurcate_generator_with_its_true_closed_half_jet_is_read_with_the_original_initial_vector_and_positive_scale_in_the_whole_attained_outgoing_native_clock
