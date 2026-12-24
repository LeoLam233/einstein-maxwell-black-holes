import TOD6_OTHER_END_ACTUAL_C30R_THE_ONE_TRUE_COORIENTED_SECTION_CONSTRUCTED_FROM_THE_ORIGINAL_MARKED_CUT_HAS_PROPER_SIGNED_DEGREE_ONE_ON_THE_ENTIRE_ACTUAL_STATIONARY_QUOTIENT_IN_ITS_OWN_PHYSICAL_VOLUME_R5
import TOD6_HORIZON_GRAPH_DENSITY_ZERO_TESTS_R6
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

open Tod4 Tod3.SpinClifford Tod3.RestHarmonic MeasureTheory Matrix

/-- On arbitrarily small real receiving balls there is a true smooth test
with compact support, total integral one and strictly positive centre. -/
theorem originalEnd_a_normalized_compact_top_test_with_unit_integral_exists_in_every_actual_open_spatial_room
    (O:Set SpaceModel)(op:IsOpen O)(w:SpaceModel)(ow:w∈O):
    ∃(f:SpaceModel→ℝ)(K:Set SpaceModel),ContDiff ℝ ∞ f ∧ IsCompact K ∧ K⊆O ∧
      (∀z∉K,f z=0) ∧ (∀z,0≤f z) ∧ 0<f w ∧ (∫z,f z)=1:=by
  obtain ⟨r,pos,ball⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds ow)
  let ψ:ContDiffBump w:=⟨r/4,r/2,by positivity,by linarith⟩
  let K:=tsupport (ψ:SpaceModel→ℝ)
  have sub:K⊆O:=by
    change tsupport (ψ:SpaceModel→ℝ)⊆O
    rw [ψ.tsupport_eq];exact (closedBall_subset_ball (by dsimp [ψ];linarith)).trans ball
  let m:ℝ:=∫z:SpaceModel,ψ z
  have pw:ψ w=1:=ψ.one_of_mem_closedBall (mem_closedBall_self (by dsimp [ψ];positivity))
  have mp:0<m:=integral_pos_of_integrable_nonneg_nonzero (x:=w) ψ.continuous
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport) (fun _=>ψ.nonneg) (by rw [pw];norm_num)
  let f:=fun z:SpaceModel=>m⁻¹*ψ z
  refine ⟨f,K,contDiff_const.mul ψ.contDiff,ψ.hasCompactSupport,sub,?_,?_,?_,?_⟩
  · intro z h;have hz:ψ z=0:=by by_contra nz;exact h (subset_tsupport _ nz)
    change m⁻¹*ψ z=0;rw [hz,mul_zero]
  · intro z;exact mul_nonneg (inv_nonneg.mpr mp.le) ψ.nonneg
  · change 0<m⁻¹*ψ w;rw [pw,mul_one];exact inv_pos.mpr mp
  · change (∫z:SpaceModel,m⁻¹*ψ z)=1
    rw [integral_const_mul];exact inv_mul_cancel₀ mp.ne'

/-- This result concerns the original physical projection, not a formal
degree assigned to a chosen reference. The image is closed by properness;
a genuine nonnegative target bump detects any alleged missing point. -/
theorem OriginalC30RSignedDegreeSection.every_original_stationary_orbit_in_the_full_exterior_has_an_actual_point_on_this_same_smooth_cooriented_section
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H):
    Surjective (fun v:R.sectionSet=>H.actualOrbitProjection v.val):=by
  classical
  let G:=R.sectionSet;let Q:=OrbitSpace H.flow H.outside
  let _ : Nonempty G := ⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  let π:=fun v:G=>H.actualOrbitProjection v.val
  letI:T2Space Q:=H.actualOutsideOrbitT2
  obtain ⟨B,B',ε,E,_,_,_,_,_,cover,_,reads⟩:=
    R.the_same_original_physical_section_has_local_signed_degree_one_against_all_compact_top_tests_in_every_true_positively_oriented_orbit_room
  have cl:IsClosed (range π):=by
    have c:=R.proper.isClosedMap (univ:Set G) isClosed_univ
    simpa only [image_univ] using c
  intro q
  by_contra miss
  have no:q∉range π:=miss
  obtain ⟨e,ee,eq⟩:=cover q
  obtain ⟨O,oo,ow,_,deg⟩:=reads q e ee eq
  let U:=O∩(e.target∩e.symm ⁻¹' (range π)ᶜ)
  have ou:IsOpen U:=oo.inter (e.symm.continuousOn.isOpen_inter_preimage e.open_target cl.isOpen_compl)
  have wU:e q∈U:=⟨ow,e.map_source eq,show e.symm (e q)∉range π from (e.left_inv eq).symm ▸ no⟩
  obtain ⟨f,K,fs,kc,ku,off,_,_,unit⟩:=originalEnd_a_normalized_compact_top_test_with_unit_integral_exists_in_every_actual_open_spatial_room U ou (e q) wU
  have null:actualOriginalProjectionLocalSignedScalar B' π e f=0:=by
    funext p
    by_cases v:π p∈e.source
    · have n:e (π p)∉K:=by
        intro z
        have h:e.symm (e (π p))∉range π:=(ku z).2.2
        exact h ((e.left_inv v).symm ▸ mem_range_self p)
      have zv:f (e (π p))=0:=off _ n
      have vr:actualOriginalProjectionWriting B' (e∘π) p (B'.chart p p)=e (π p):=by
        change e (π ((B'.chart p).symm (B'.chart p p)))=e (π p)
        rw [(B'.chart p).left_inv (B'.memSource p)]
      have vv:p∈π⁻¹' e.source:=v
      simp only [actualOriginalProjectionLocalSignedScalar,indicator_of_mem vv,actualOriginalProjectionGlobalSignedScalar,
        actualOriginalSignedPiolaScalar,vr,zv,mul_zero,zero_div,Pi.zero_apply]
    · have vv:p∉π⁻¹' e.source:=v
      simp only [actualOriginalProjectionLocalSignedScalar,indicator_of_notMem vv,Pi.zero_apply]
  have a:=deg f K fs kc (fun y hy=>(ku hy).1) off
  change (∫v,actualOriginalProjectionLocalSignedScalar B' π e f v ∂B'.volume)=∫y,f y at a
  rw [null,unit] at a
  simpa using a

theorem ClassificationInput.the_original_marked_cut_already_produces_one_actual_mixed_smooth_acausal_section_meeting_every_stationary_orbit_of_the_entire_domain
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
    ∃R:OriginalC30RSignedDegreeSection H,∀q:OrbitSpace H.flow H.outside,
      ∃z:R.sectionSet,H.actualOrbitProjection z.val=q:=by
  obtain ⟨R⟩:=H.the_one_original_raw_marked_section_itself_has_all_the_physical_inputs_to_signed_degree_including_its_true_interior_finite_labels_and_distinguished_remote_sheet core z₀
  exact ⟨R,R.every_original_stationary_orbit_in_the_full_exterior_has_an_actual_point_on_this_same_smooth_cooriented_section⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_marked_cut_already_produces_one_actual_mixed_smooth_acausal_section_meeting_every_stationary_orbit_of_the_entire_domain
