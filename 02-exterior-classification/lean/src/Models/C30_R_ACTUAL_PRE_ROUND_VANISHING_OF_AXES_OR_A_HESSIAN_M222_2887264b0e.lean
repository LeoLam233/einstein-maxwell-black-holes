import TOD2_C30R_ACTUAL_TWO_WAY_COMMUNICATION_ON_THE_ORIGINAL_DOC_EXCLUDES_ANY_LOW_REGION_WITH_TIMELIKE_PHYSICAL_GRADIENT_WITHOUT_CONNECTIVITY_OF_SUBLEVELS_OR_A_SHARED_TIME_ORIENTATION_M221
import TOD2_C30R_ACTUAL_THE_TRUE_FINAL_SECTION_NORMAL_AND_THE_SAME_REGISTERED_DIRAC_FRAME_IDENTIFY_THE_SPATIAL_ENERGY_AND_CARTAN_COMPONENT_IN_THE_ORIGINAL_SPACETIME_RADIAL_BARRIER_M166
import TOD2_FORWARD_KN_ACTUAL_FOR_EVERY_RADIAL_THRESHOLD_THE_SAME_ORIGINAL_ADM_HARMONIC_ELECTROMAGNETIC_SCALAR_IS_STRICTLY_ABOVE_IT_ALONG_ONE_TRUE_FIXED_REMOTE_KILLING_LINE_FOR_ALL_TIME_M74

/-! C30R §9 before proving any parallelism. A nonzero constant k=X(u)
would make grad_g p timelike throughout a sufficiently low radial sublevel,
regardless of which way its different components point in time. One actual
small-lapse end reaches the sublevel, while the original ADM end gives a
two-way chronological line above it. Only the actual E on the small-lapse
part needs a uniform bound; no end sphere, null generator, marked angular
axis, completed cylinder or connected shell is needed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function RestHarmonic Tod4 SpinClifford SpinEnd PairedGeometry SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_on_the_true_original_DOC_the_constant_measured_Cartan_drift_of_its_one_Dirac_field_vanishes_already_before_round_development_using_only_a_small_lapse_end_and_bounded_electric_field_in_the_low_region
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ d k:ℝ)
    (S₀:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (Ef X db:OrbitSpace H.flow H.outside→V3) (b:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q)):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let p:=knActualPhysicalOriginalRadialPotential H D
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀v:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0) →
    (∀q,0<N q) → (∀q,0<p q) → (∀q,p q^2-N q^2=d^2) →
    (∀q,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q (C.chart q q)) v) →
    (∀q,actualNativeFrameD (C.metric q) (p∘(C.chart q).symm) (C.chart q q)=N q • Ef q) →
    (∀q,dot3 (Ef q) (X q)=k) →
    (∃B:ℝ,0≤B ∧ ∀q,N q≤1→sq3 (Ef q)≤B) →
    (∃inner:ℕ→OrbitSpace H.flow H.outside,Tendsto (N∘inner) atTop (𝓝 0)) → k=0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met N p ss ec ei unit orth np pp gap sp dp axial bounded sequence
  by_contra nz
  obtain ⟨B,bp,cap⟩:=bounded
  obtain ⟨inner,small⟩:=sequence
  let A:=knActualFourSectionalReadsForThePhysicalSignedRadialDual H D σ C
  let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
  let L:=fun q=>N q^2*sq3 (Ef q)-k^2
  have ps:ContMDiffOn STModel RModel ∞ P H.outside:=
    kn_actual_the_true_ADM_radial_Ernst_potential_is_smooth_on_the_real_DOC_from_its_own_positive_orbit_values_without_any_spacetime_regularity_input H D pp
  have all:=kn_actual_the_single_true_stationary_section_controls_the_genuine_radial_gradient_and_its_signed_length_on_the_entire_original_DOC
    H D σ sec L (fun z hz=>(ps.contMDiffAt (H.actualOutside_isOpen.mem_nhds hz)).mdifferentiableAt (by simp)) (fun q=>by
      obtain ⟨density,_,w,ev,value⟩:=kn_actual_the_one_original_spatial_jet_and_the_true_metric_of_its_registered_Dirac_section_give_the_signed_four_dimensional_Ernst_gradient_without_measuring_a_Dirac_equality_anywhere_off_the_section
        H D σ sec C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q) (source q) pp (sp q)
      obtain ⟨nn,ee,xx⟩:=kn_actual_the_squared_radial_energy_and_axial_drift_measured_on_the_original_DOC_come_from_exactly_the_same_true_spin_frame_E_and_X_and_the_same_physical_normal_lapse
        H D σ sec ν C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q) (source q) ss (ec q) (ei q) unit orth np (sp q) (dp q)
      refine ⟨w,ev,(A q).1,density,?_⟩
      change H.g (σ q).val w w=(A q).1*((A q).2.1^2*(A q).2.2.1-(A q).2.2.2^2) at value
      change (A q).2.1=N q at nn
      change (A q).2.2.1=sq3 (Ef q) at ee
      change (A q).2.2.2=dot3 (Ef q) (X q) at xx
      rw [nn,ee,xx,axial] at value
      exact value)
  have repr(v:H.actualOutsideOpen):p (H.actualOrbitProjection v)=P v.val:=
    kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D v
  let ε:ℝ:=min 1 (k^2/(B+1))
  have b1:0<B+1:=by linarith
  have eps:0<ε:=lt_min zero_lt_one (div_pos (sq_pos_of_ne_zero nz) b1)
  let r:=Real.sqrt (d^2+ε)
  have rp:0≤r:=Real.sqrt_nonneg _
  have rr:r^2=d^2+ε:=Real.sq_sqrt (by linarith [sq_nonneg d])
  obtain ⟨u,hu,high,_⟩:=kn_actual_each_scalar_barrier_threshold_admits_one_genuine_remote_original_Killing_line_above_it_at_all_real_times_communicating_in_both_directions_with_every_original_DOC_event H τ D mass r
  have hard:=kn_actual_the_original_two_way_DOC_excludes_any_low_scalar_region_with_timelike_physical_gradient_without_a_connected_shell_or_a_common_time_orientation_on_different_parts_of_the_low_region
    H u hu P r (ps.of_le (by simp)) (fun t=>(high t).le) (fun z hz low=>by
      let v:H.actualOutsideOpen:=⟨z,hz⟩
      let q:=H.actualOrbitProjection v
      have pr:p q<r:=(repr v).trans_lt low
      have sq:p q^2<r^2:=by simpa only [pow_two] using mul_self_lt_mul_self (pp q).le pr
      have nn:N q^2<ε:=by linarith only [gap q,rr,sq]
      have nl:N q≤1:=by
        by_contra! bad
        have bd:=mul_self_lt_mul_self zero_le_one bad
        have hi:N q^2<1:=nn.trans_le (min_le_left _ _)
        nlinarith
      have nB:N q^2*(B+1)<k^2:=(lt_div_iff₀ b1).mp (nn.trans_le (min_le_right _ _))
      have nE:=mul_le_mul_of_nonneg_left (cap q nl) (sq_nonneg (N q))
      have lv:L q<0:=by dsimp [L];nlinarith only [nE,nB,sq_nonneg (N q)]
      obtain ⟨w,row,δ,δp,value⟩:=all v
      exact ⟨w,row,value.trans_lt (mul_neg_of_pos_of_neg δp lv)⟩)
  have sqsmall:Tendsto (fun j:ℕ=>N (inner j)^2) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,zero_pow (by decide : 2≠0)] using small.pow 2
  obtain ⟨i,hi⟩:=(sqsmall.eventually (Iio_mem_nhds eps)).exists
  have low:p (inner i)<r:=by
    by_contra! ge
    have bd:=mul_self_le_mul_self rp ge
    change N (inner i)^2<ε at hi
    nlinarith only [gap (inner i),rr,bd,hi]
  have eq:p (inner i)=P (σ (inner i)).val:=by
    have eq:=repr (σ (inner i));rw [sec] at eq;exact eq
  exact (not_lt_of_ge (hard _ (σ (inner i)).property)) (eq ▸ low)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_the_true_original_DOC_the_constant_measured_Cartan_drift_of_its_one_Dirac_field_vanishes_already_before_round_development_using_only_a_small_lapse_end_and_bounded_electric_field_in_the_low_region
