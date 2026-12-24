import TOD6_OTHER_END_ACTUAL_THE_CLOSED_FINITE_CHART_BUFFERS_OF_THE_ORIGINAL_TUBE_AND_A_UNIFORM_TRUE_JACOBIAN_LOWER_PRICE_PERSIST_IN_ITS_ACTUAL_EUCLIDEAN_TERMINAL_SCREEN_AT_ALL_TIMES
import TOD6_OTHER_END_ACTUAL_THE_EUCLIDEAN_TIME_FIRST_TERMINAL_MAP_OWNS_THE_EXACT_NATIVE_MANIFOLD_DERIVATIVE_ON_EVERY_REBASED_ORIGINAL_COLUMN_R4
import TOD6_OTHER_END_ACTUAL_THE_NATIVE_TANGENT_SLOTS_ON_THE_GENUINE_TIME_FIRST_TUBE_AND_ITS_UNIT_SPHERE_JACOBIAN_BOUND_PRODUCE_THE_ACTUAL_FINITE_PHYSICAL_POINT_IN_THE_SAME_BUFFERED_CHART
import TOD6_OTHER_END_ACTUAL_ALL_TRUE_ORIGINAL_FINITE_AND_INFINITE_AFFINE_TUBE_METRIC_SLOTS_COEXIST_ON_ONE_COMMON_MARKED_RADIUS_WITH_THE_SAME_PHYSICAL_ALPHA_KAPPA_AND_THE_ORIGINAL_TIME_ORIENTATION_R2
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

def ClassificationInput.OwnsEuclideanFinitePhysicalMetricData {P:Type*}
    (H:ClassificationInput (M:=M) (S:=S)) (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P) (f:P→ℝ):Prop:=
  ∃ δ C:ℝ,0<δ ∧ 0≤C ∧ ∀ z:P,∀ q∈horizonGeneratorPositiveTube HorizonPhysicalScreen δ δ,
    Nonempty (H.FinitePhysicalTubePoint (H.originalOrdinaryEuclideanTerminalMap (γ z) L W (E z)) (fun t:ℝ=>f (σ z t)) C (1/2) (1/2) 2 q)

theorem ClassificationInput.other_end_actual_every_positive_euclidean_terminal_point_of_the_original_marked_tube_owns_the_real_finite_affine_C30R_geometry_without_any_additional_pointwise_data
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (σ:P→ℝ→P) (f:P→ℝ) (hAt:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E)
    (hB:H.OwnsEuclideanClosedTerminalTubeAtlas γ L W E) (hM:H.OwnsEntireIntrinsicOrdinaryAffineTubeMetric γ L W E σ f):
    H.OwnsEuclideanFinitePhysicalMetricData γ L W E σ f:=by
  obtain ⟨I,η,_,_,hη,_,_,hA⟩:=hAt
  obtain ⟨_,_,_,d,c,hd,hc,hE⟩:=hB
  obtain ⟨R,C,hR,hC,h⟩:=hM
  let δ:=min η (min d R)
  have hδ:0<δ:=lt_min hη (lt_min hd hR)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro z q hq
  let F:=H.originalMarkedOrbitTube (γ z) L W (E z)
  let Φ:=H.originalOrdinaryEuclideanTerminalMap (γ z) L W (E z)
  let A:=originalEuclideanTimeFirstTubeRebase
  let a:ℝ×ℝ:=(q.2.1 0,q.2.1 1)
  let r:=q.2.2
  let s:=q.1
  let w:ℝ×(ℝ×ℝ):=(r,a)
  have hβ:‖q.2.1‖<δ:=hq.1
  have hr:0<r ∧ r<δ:=hq.2
  have ha:‖a‖<δ:=(original_terminal_hilbert_screen_is_at_least_the_true_native_pair_norm _).trans_lt hβ
  have hw:‖w‖<η:=by change max ‖r‖ ‖a‖<η; rw [Real.norm_eq_abs,abs_of_pos hr.1];exact (max_lt hr.2 ha).trans_le (min_le_left _ _)
  obtain ⟨i,_,hNative,_⟩:=hA w hw z s
  have hD:MDifferentiableAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F (A q):=(H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
    (γ i 0) F (A q) 0 0 hNative.1 (hNative.2.differentiableAt (by norm_num))).1
  have hJet:=original_terminal_rebase_of_a_genuine_native_tube_preserves_its_actual_intrinsic_manifold_jet_on_every_terminal_direction F q hD
  obtain ⟨j,_,_,hS,hD',hL⟩:=hE z q (hβ.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (by rw [abs_of_pos hr.1];exact hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  let G:=H.originalIntrinsicTwoSlot F (A q)
  let J:RealAffineTerminalTubeParameters→L[ℝ]SpaceTimeModel:=mfderiv 𝓘(ℝ,RealAffineTerminalTubeParameters) STModel Φ q
  have pair(u v:RealAffineTerminalTubeParameters):H.g (Φ q) (J u) (J v)=G (A u) (A v):=
    congrArg₂ (fun x y:SpaceTimeModel=>H.g (Φ q) x y) (hJet u) (hJet v)
  obtain ⟨hm,hM',hn,hs,hscr,hpast,hss,hmix,hsp⟩:=h z s a (ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le r
    ⟨hr.1.le,(hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le⟩
  let disk:=H.originalMarkedOrbitDisk (γ z) (E z) a
  let k:=H.originalMarkedOrbitRadial (γ z) L (E z) (a,s)
  let α:=H.g (disk s) (H.timeDirection (disk s)) (velocity disk s)/H.g (disk s) (H.timeDirection (disk s)) k
  let n:=horizonTubeR (B:=HorizonPhysicalScreen)
  let u:=horizonTubeS (B:=HorizonPhysicalScreen)
  apply H.other_end_actual_intrinsic_tube_slots_and_the_unit_Jacobian_margin_give_the_terminal_written_finite_physical_point_in_the_actual_chart
    Φ (fun t:ℝ=>f (σ z t)) (γ j 0) q C (1/2) (1/2) 2 α c hm.le hM'.le hc hS hD' (fun v hv=>by simpa only [hv,mul_one] using hL v)
  refine ⟨(pair n n).trans hn,(pair n u).trans hs,fun v=>(pair n (horizonTubeB v)).trans (hscr (v 0,v 1)),?_,?_,?_,?_⟩
  · exact (congrArg (fun b:SpaceTimeModel=>0<H.g (Φ q) b (H.timeDirection (Φ q))) (hJet n)).mpr hpast
  · change |H.g (Φ q) (J u) (J u)+2*α*f (σ z s)*r|≤C*r^2
    rw [pair]
    exact hss
  · intro v
    change |H.g (Φ q) (J u) (J (horizonTubeB v))|≤C*(r*‖v‖)
    rw [pair]
    exact (hmix (v 0,v 1)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (original_terminal_hilbert_screen_is_at_least_the_true_native_pair_norm v) hr.1.le) hC)
  · intro v
    have hh:‖v‖^2=(v 0)^2+(v 1)^2:=(true_original_signed_terminal_and_physical_tube_labels_agree_with_both_direction_prices_and_exact_euclidean_energy q v).2.2.2.2.2.2
    change (1/2)*‖v‖^2≤H.g (Φ q) (J (horizonTubeB v)) (J (horizonTubeB v))
    rw [pair,hh]
    calc (1/2:ℝ)*((v 0)^2+(v 1)^2)=((v 0)^2+(v 1)^2)/2:=by ring
         _≤_ := (hsp (v 0,v 1)).1
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_every_positive_euclidean_terminal_point_of_the_original_marked_tube_owns_the_real_finite_affine_C30R_geometry_without_any_additional_pointwise_data
