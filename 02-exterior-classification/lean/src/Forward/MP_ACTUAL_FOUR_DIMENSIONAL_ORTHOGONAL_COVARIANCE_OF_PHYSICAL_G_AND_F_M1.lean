import TOD2_FORWARD_MP_ACTUAL_FOUR_ORTHOGONAL_ACTION_MOVES_ALL_CENTERS_AND_KEEPS_TIME_M1
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_MODEL_MATCHES_NATIVE_SAME_FIELDS_R9
import TOD2_REALIZATION_MP_ACTUAL_CARTESIAN_EXTERIOR_PHYSICAL_FARADAY_BILINEAR_R5
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_ANGULAR_COULOMB_DENSITY_R10

/-! Convert the original transported positions and variations into the
same two matrices used by the actual four-dimensional Hodge. The
matrix is the Jacobian of the true spacetime map, in exactly the
order old = Jᵀ new J. -/
namespace EMClassification.MPCenters
open Set Function Topology ConverseGlue GeodesicPath Tod3.ChartCovariance Tod3.Recovery
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_published_cartesian_slots_read_the_same_native_two_matrix_forms
    (P:MPCenters k) (z:E) (Z:z∈MPregion P) (u v:E):
    chartB P.actualMPFullNativeMetric z u v=P.metric (MPchartPoint P Z) (MPslots u) (MPslots v)∧
    chartB P.actualMPFullNativeFaraday z u v=P.maxwell (MPchartPoint P Z).2 (MPslots u) (MPslots v) := by
  have native:z∈(P.actualMPExteriorOpen:Set E):=(mp_actual_published_region_is_same_native_Cartesian_exterior P) ▸ Z
  exact ⟨P.actual_mp_manifold_ext_metric_bilinear ⟨z,native⟩ u v,P.actual_mp_cartesian_original_Faraday_bilinear ⟨z,native⟩ u v⟩

theorem mp_actual_orthogonal_time_preserving_change_pulls_both_native_matrices_back
    (P:MPCenters k) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (z:E) (Z:z∈MPregion P) :
    let Q:=P.mpActualOrthogonallyRelabeledConfiguration A
    let T:=mpActualRelabelSpaceTime A
    let J:=fluxTransferMatrix T
    P.actualMPFullNativeMetric z=J.transpose*Q.actualMPFullNativeMetric (T z)*J∧
    P.actualMPFullNativeFaraday z=J.transpose*Q.actualMPFullNativeFaraday (T z)*J := by
  intro Q T J
  let R:=mpActualOrthogonalSpatialRelabeling A
  have Z':T z∈MPregion Q:=(P.mp_actual_orthogonally_relabelled_regions_are_genuinely_mutual_images A z).2 Z
  have sp (v:E):MPslots (T v)=((MPslots v).1,R (MPslots v).2):=
    Prod.ext (mp_actual_four_orthogonal_relabel_reads_same_clock_and_rotated_space A v).1
      (mp_actual_four_orthogonal_relabel_reads_same_clock_and_rotated_space A v).2.2
  have pt:MPchartPoint Q Z'=((MPchartPoint P Z).1,P.mpActualTransportExteriorPosition A (MPchartPoint P Z).2):=
    Prod.ext (mp_actual_four_orthogonal_relabel_reads_same_clock_and_rotated_space A z).1
      (Subtype.ext (mp_actual_four_orthogonal_relabel_reads_same_clock_and_rotated_space A z).2.2)
  have cov (u v:E):
      chartB Q.actualMPFullNativeMetric (T z) (T u) (T v)=chartB P.actualMPFullNativeMetric z u v ∧
      chartB Q.actualMPFullNativeFaraday (T z) (T u) (T v)=chartB P.actualMPFullNativeFaraday z u v := by
    obtain ⟨pq,qf⟩:=Q.mp_actual_published_cartesian_slots_read_the_same_native_two_matrix_forms (T z) Z' (T u) (T v)
    obtain ⟨pg,pf⟩:=P.mp_actual_published_cartesian_slots_read_the_same_native_two_matrix_forms z Z u v
    obtain ⟨g,f⟩:=P.mp_actual_orthogonal_remarking_preserves_g_and_original_electric_two_form A (MPchartPoint P Z) (MPslots u) (MPslots v)
    rw [pt,sp,sp] at pq qf
    exact ⟨pq.trans (g.trans pg.symm),qf.trans (f.trans pf.symm)⟩
  constructor
  · ext i j
    exact (chartB_axes _ z i j).symm.trans (((cov (eAxis i) (eAxis j)).1.symm).trans
      (fluxTransferMatrix_pair _ (T z) T i j).symm)
  · ext i j
    exact (chartB_axes _ z i j).symm.trans (((cov (eAxis i) (eAxis j)).2.symm).trans
      (fluxTransferMatrix_pair _ (T z) T i j).symm)
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_published_cartesian_slots_read_the_same_native_two_matrix_forms
#print axioms EMClassification.MPCenters.mp_actual_orthogonal_time_preserving_change_pulls_both_native_matrices_back
