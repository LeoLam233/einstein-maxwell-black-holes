import TOD6_OTHER_END_ACTUAL_REAL_JACOBIAN_INJECTIVITY_OF_A_GENUINE_TUBE_IN_ANY_ADMITTED_OUTPUT_CHART_PERSISTS_IN_ITS_OWN_CENTRAL_SPACETIME_CHART_AT_THE_SAME_PHYSICAL_POINT_R5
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

def ClassificationInput.OwnsAllActualEuclideanInfiniteTubeSlots {P:Type*}
    (H:ClassificationInput (M:=M) (S:=S)) (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P) (f:P→ℝ):Prop:=
  ∃ R C:ℝ,0<R ∧ 0≤C ∧ ∀ z:P,∀ q:RealAffineTerminalTubeParameters,‖q.2.1‖<R ∧ 0<q.2.2 ∧ q.2.2<R →
    let Ψ:=H.originalOrdinaryEuclideanTerminalMap (γ z) L W (E z)
    let p:=Ψ q
    let e:=extChartAt STModel p
    let j:=fderiv ℝ (e ∘ Ψ) q
    let B:=chartB (coordTensor H.g p) (e p)
    let n:=j (horizonTubeR (B:=HorizonPhysicalScreen))
    let t:=j (horizonTubeS (B:=HorizonPhysicalScreen))
    let d:=fun b:HorizonPhysicalScreen=>j (horizonTubeB b)
    ContinuousAt Ψ q ∧ ContDiffAt ℝ (1+1) (e ∘ Ψ) q ∧ Injective j ∧ ∃ α:ℝ,1/2≤α ∧ B n n=0 ∧ B n t=α ∧ (∀ b,B n (d b)=0) ∧
      |B t t+2*α*f (σ z q.1)*q.2.2|≤C*q.2.2^2 ∧ (∀ b,|B t (d b)|≤C*(q.2.2*‖b‖)) ∧ ∀ b,B (d b) (d b)≤2*‖b‖^2

theorem ClassificationInput.other_end_actual_one_true_euclidean_terminal_tube_owns_its_central_chart_and_real_infinite_branch_metric_including_every_upper_screen_direction
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (σ:P→ℝ→P) (f:P→ℝ) (hAt:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E)
    (hB:H.OwnsEuclideanClosedTerminalTubeAtlas γ L W E) (hM:H.OwnsEntireIntrinsicOrdinaryAffineTubeMetric γ L W E σ f):
    H.OwnsAllActualEuclideanInfiniteTubeSlots γ L W E σ f:=by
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
  let e₀:=extChartAt STModel (Φ q)
  have hJorig:Injective (fderiv ℝ ((extChartAt STModel (γ j 0)) ∘ Φ) q):=by
    intro u v huv
    have hc':=hL (u-v)
    rw [map_sub,huv,sub_self,norm_zero] at hc'
    have hz:‖u-v‖=0:=by nlinarith only [hc',hc,norm_nonneg (u-v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  obtain ⟨hSm,hInj⟩:=H.actual_C2_tube_injective_written_jet_in_one_true_chart_has_an_injective_jet_in_its_own_central_chart Φ q (γ j 0) hS hD' hJorig
  have hΦ:ContinuousAt Φ q:=(H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
    (γ j 0) Φ q 0 0 hS (hD'.differentiableAt (by norm_num))).1.continuousAt
  have hnear:∀ᶠ x in 𝓝 q,Φ x∈e₀.source:=hΦ.preimage_mem_nhds ((isOpen_extChartAt_source (Φ q)).mem_nhds (mem_extChartAt_source _))
  let J₀:=fderiv ℝ (e₀ ∘ Φ) q
  let B₀:=chartB (coordTensor H.g (Φ q)) (e₀ (Φ q))
  have cred(v w:RealAffineTerminalTubeParameters):B₀ (J₀ v) (J₀ w)=G (A v) (A w):=
    (H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
      (Φ q) Φ q v w hnear (hSm.differentiableAt (by norm_num))).2.trans (pair v w)
  refine ⟨hΦ,hSm,hInj,α,hm.le,(cred n n).trans hn,(cred n u).trans hs,fun v=>(cred n (horizonTubeB v)).trans (hscr (v 0,v 1)),?_,?_,?_⟩
  · change |B₀ (J₀ u) (J₀ u)+2*α*f (σ z s)*r|≤C*r^2
    rw [cred]
    exact hss
  · intro v
    change |B₀ (J₀ u) (J₀ (horizonTubeB v))|≤C*(r*‖v‖)
    rw [cred]
    exact (hmix (v 0,v 1)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (original_terminal_hilbert_screen_is_at_least_the_true_native_pair_norm v) hr.1.le) hC)
  · intro v
    have hh:‖v‖^2=(v 0)^2+(v 1)^2:=(true_original_signed_terminal_and_physical_tube_labels_agree_with_both_direction_prices_and_exact_euclidean_energy q v).2.2.2.2.2.2
    change B₀ (J₀ (horizonTubeB v)) (J₀ (horizonTubeB v))≤2*‖v‖^2
    rw [cred,hh]
    exact (hsp (v 0,v 1)).2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_one_true_euclidean_terminal_tube_owns_its_central_chart_and_real_infinite_branch_metric_including_every_upper_screen_direction
