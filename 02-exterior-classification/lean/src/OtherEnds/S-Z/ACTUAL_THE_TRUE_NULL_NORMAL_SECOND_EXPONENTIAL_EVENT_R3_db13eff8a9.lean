import TOD6_OTHER_END_ACTUAL_ANY_COMPACT_FAMILY_OF_GENUINE_MOVING_BASE_NORMALS_IN_THE_ORIGINAL_PHYSICAL_TANGENT_PHASE_HAS_ONE_FINITE_ATLAS_AND_A_COMMON_SYMMETRIC_AFFINE_HEIGHT_FOR_ITS_TRUE_SECOND_EXPONENTIALS_R3
import TOD6_OTHER_END_ACTUAL_A_GENUINE_COMPACT_FAMILY_OF_DISPLACED_ORDINARY_SCREEN_CENTERS_WITH_ITS_PHYSICAL_POSITIVE_LONGITUDINAL_CLOCK_AND_CANONICAL_PAST_NULL_HAS_THE_TRUE_DOC_ON_EXACTLY_THE_POSITIVE_HEIGHT_SIDE_R3
import TOD6_OTHER_END_ACTUAL_ON_ONE_AND_THE_SAME_ORIGINAL_ORDINARY_COMPACT_UNIT_FLOW_THE_COMPLETE_TRUE_TUBE_HAS_POSITIVE_CLOCK_CANONICAL_NULL_TRANSVERSE_AND_EXACT_UNIT_SCREEN_PAIRINGS_AT_EVERY_REAL_TIME_R4
import TOD6_OTHER_END_ACTUAL_THE_ROUGH_COMPACT_MARKED_FAMILY_HAS_ONE_FULL_SCREEN_DISK_ON_WHICH_ITS_ACTUAL_MOVING_BASE_AND_ITS_CANONICAL_SECOND_EXPONENTIAL_NULL_ARE_A_CONTINUOUS_PHYSICAL_TANGENT_PHASE_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6900
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


def ClassificationInput.OwnsActualSecondStageRadialFlights
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel):Prop :=
  ∃ R d:ℝ,0<R ∧ 0<d ∧ ∀ z:P,∀ a:ℝ×ℝ,‖a‖≤R →
    let q:=H.originalMarkedOrbitDisk (γ z) (E z) a 0
    let N:=H.originalMarkedOrbitTransverse (γ z) L W (E z) (a,0)
    let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
    ∃ j:M,∃ c:ℝ→GeodesicState,TrueGeodesicArc (coordTensor H.g j) (extChartAt STModel j).target c (Icc (-d) d) ∧
      c 0=phaseIn j (q,N) ∧ ∀ r∈Icc (-d) d, Ψ (r,(a,0))∈(extChartAt STModel j).source ∧ (extChartAt STModel j) (Ψ (r,(a,0)))=(c r).1

theorem ClassificationInput.other_end_actual_the_same_canonical_second_tube_exponential_on_a_uniform_closed_first_disk_owns_its_own_unscaled_physical_null_geodesic_around_every_mark
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (γ:P→ℝ→M) (hb:Continuous (fun z:P => γ z 0)) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ p:M,∀ t∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) t)
    (hPair:∀ x:P,let b:=γ x 0;H.g b (L b) (W b)≠0)
    (hSc:∀ x:P,let b:=γ x 0;LightScreen (H.g b) (L b) (E x 0 0) (E x 1 0))
    (hSt:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    :H.OwnsActualSecondStageRadialFlights γ L W E := by
  classical
  rcases isEmpty_or_nonempty P with hE|hNE
  · let _ : IsEmpty P:=hE
    exact ⟨1,1,zero_lt_one,zero_lt_one,fun z => isEmptyElim z⟩
  let _ : Nonempty P:=hNE
  let F:=fun (a:ℝ×ℝ) (z:P) => H.originalMarkedOrbitDisk (γ z) (E z) a
  let K:=fun (a:ℝ×ℝ) (z:P) => H.originalMarkedOrbitRadial (γ z) L (E z) (a,0)
  let n:=fun (a:ℝ×ℝ) (z:P) => H.originalMarkedOrbitTransverse (γ z) L W (E z) (a,0)
  let Φ:=fun q:(ℝ×ℝ)×P => (⟨(F q.1 q.2 0,n q.1 q.2)⟩:OriginalHorizonPhase M)
  obtain ⟨c,hc,hC⟩:=H.other_end_actual_true_displaced_disk_base_and_same_canonical_second_stage_null_have_joint_physical_phase_continuity_on_a_uniform_disk
    γ hb L W E hW hPair hSc hSt
  let R:=c/2
  have hR:0<R:=half_pos hc
  have hRD:R<c:=half_lt_self hc
  let B:=Metric.closedBall (0:ℝ×ℝ) R
  let _ : CompactSpace B:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A:=fun x:B×P => ((x.1.val,x.2):((ℝ×ℝ)×P))
  let A₁:=fun x:B×P => x.1.val
  let A₂:=fun x:B×P => x.2
  have hA:Continuous A:=(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hU(x:B×P):‖x.1.val‖<c:=(show ‖x.1.val‖≤R from by simpa only [B,mem_closedBall,dist_zero_right] using x.1.property).trans_lt hRD
  have hΦ:Continuous (Φ ∘ A):=continuous_iff_continuousAt.mpr (fun x =>
    (hC (A₁ x) (hU x) (A₂ x)).comp (f:=A) hA.continuousAt)
  let b:=fun x:B×P => F (A₁ x) (A₂ x) 0
  let k:=fun x:B×P => K (A₁ x) (A₂ x)
  let N:=fun x:B×P => n (A₁ x) (A₂ x)
  have hB:Continuous b:=(original_horizon_phase_base_continuous (M:=M)).comp (f:=Φ ∘ A) hΦ
  have hNread(x:B×P):ContinuousAt (fun y:B×P => chartForward (b x) (b y) (N y)) x:=
    ((H.original_horizon_phase_chart_read_continuousAt (b x) (Φ (A x)) (mem_extChartAt_source _)).comp (f:=Φ ∘ A) hΦ.continuousAt).snd
  have h0:(0:ℝ×ℝ)∈B:=by simpa only [B,mem_closedBall,dist_zero_right,norm_zero] using hR.le
  let _ : Nonempty B:=⟨⟨0,h0⟩⟩
  obtain ⟨I,d,hd,hD⟩:=H.other_end_actual_a_compact_family_of_original_normal_phases_has_uniform_signed_affine_exp_flights_in_a_finite_true_atlas b hB N hNread
  refine ⟨R,d,hR,hd,?_⟩
  intro z a ha
  let u:B:=⟨a,by simpa only [B,mem_closedBall,dist_zero_right] using ha⟩
  obtain ⟨x,_,c,hArc,hin,he⟩:=hD (u,z)
  exact ⟨b x,c,hArc,hin,he⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_same_canonical_second_tube_exponential_on_a_uniform_closed_first_disk_owns_its_own_unscaled_physical_null_geodesic_around_every_mark
