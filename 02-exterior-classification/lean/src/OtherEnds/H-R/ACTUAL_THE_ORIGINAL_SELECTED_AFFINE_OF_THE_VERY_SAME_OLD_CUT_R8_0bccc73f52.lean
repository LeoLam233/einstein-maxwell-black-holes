import TOD6_OTHER_END_ACTUAL_THE_TRUE_EUCLIDEAN_TUBE_THROUGH_AN_ORIGINAL_SELECTED_CUT_POINT_HAS_AN_EXACT_AFFINE_HEIGHT_SLAB_AS_SOON_AS_ITS_OWN_RADIAL_JET_IS_A_NONZERO_PHYSICAL_NULL_R5
import TOD6_OTHER_END_ACTUAL_EVERY_REAL_HEIGHT_GERM_OF_THE_ACTUAL_SELECTED_AFFINE_CUT_HAS_A_STRICTLY_SPACELIKE_RECONSTRUCTED_GRAPH_TANGENT_IN_ITS_OWN_REGISTERED_PHYSICAL_CHART_R7
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_NULL_RADIAL_METRIC_AND_ITS_QUADRATIC_AFFINE_CANCELLATION_GIVE_THE_INFINITE_OLD_CUT_HEIGHT_SLOPE_FROM_POSITIVITY_ON_THE_VERY_SAME_GRAPH_TANGENT_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_ACTUAL_EUCLIDEAN_TERMINAL_TUBE_HAS_ITS_INJECTIVE_C2_CENTRAL_CHART_AND_ALL_THE_TRUE_INFINITY_BRANCH_SLOTS_WITH_THE_UPPER_BOUND_ON_THE_WHOLE_EUCLIDEAN_SCREEN_R6
import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_LIFT_PAYS_HEIGHT_FROM_SLOTS_R2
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

theorem ClassificationInput.the_original_selected_infinite_affine_slice_gets_its_height_germ_and_uniform_lower_slope_from_its_actual_terminal_tube_columns
    (H:ClassificationInput (M:=M) (S:=S)) (x:H.cutInExterior) (κ:ℝ→ℝ) (hκ:ContDiff ℝ 1 κ)
    (Ψ:RealAffineTerminalTubeParameters→M) (rb rr C:ℝ) (hC:0≤C) (q:RealAffineTerminalTubeParameters)
    (hr:‖q.2.1‖<rb ∧ 0<q.2.2 ∧ q.2.2<rr) (hmem:Ψ q∈Subtype.val '' H.actualExteriorSectionComponent x)
    (hh:let p:=Ψ q;let d:=extChartAt STModel p;let j:=fderiv ℝ (d ∘ Ψ) q
       let B:=chartB (coordTensor H.g p) (d p);let n:=j (horizonTubeR (B:=HorizonPhysicalScreen));let t:=j (horizonTubeS (B:=HorizonPhysicalScreen))
       let b:=fun v:HorizonPhysicalScreen=>j (horizonTubeB v)
       ContinuousAt Ψ q ∧ ContDiffAt ℝ (1+1) (d ∘ Ψ) q ∧ Injective j ∧ ∃ α:ℝ,1/2≤α ∧ B n n=0 ∧ B n t=α ∧ (∀ v,B n (b v)=0) ∧
         |B t t+2*α*κ q.1*q.2.2|≤C*q.2.2^2 ∧ (∀ v,|B t (b v)|≤C*(q.2.2*‖v‖)) ∧ ∀ v,B (b v) (b v)≤2*‖v‖^2):
    let A:=H.originalInfiniteAffineSlice x κ Ψ rb rr
    let z:=horizonActualInfiniteAffineMap κ q
    Nonempty (HorizonActualSliceHeightGerm A z) ∧ ∀ R:HorizonActualSliceHeightGerm A z,∀ e:HorizonPhysicalScreen,‖e‖=1 →
      -(3*C+2)*z.2^2≤(horizonGraphHeightVector e R.h z).2:=by
  let p:=Ψ q
  let d:=extChartAt STModel p
  let j:=fderiv ℝ (d ∘ Ψ) q
  let n:=j (horizonTubeR (B:=HorizonPhysicalScreen))
  let t:=j (horizonTubeS (B:=HorizonPhysicalScreen))
  let z:=horizonActualInfiniteAffineMap (B:=HorizonPhysicalScreen) κ q
  let P:=horizonGeneratorAffineFactor κ q.1
  let u:=z.2
  have hP:0<P:=horizon_generator_affine_factor_positive κ _
  have hPu:P*u=q.2.2:=by change P*(q.2.2/P)=q.2.2;field_simp [hP.ne']
  have hu:0<u:=div_pos hr.2.1 hP
  obtain ⟨hΨ,hD,hI,α,ha,hnn,hnt,hnb,hss,hm,hbb⟩:=hh
  have en: (horizonTubeR (B:=HorizonPhysicalScreen))≠0:=by intro h;have k:=congrArg (fun u:RealAffineTerminalTubeParameters=>u.2.2) h;norm_num [horizonTubeR] at k
  have hne:n≠0:=by intro h;exact en (hI (h.trans (map_zero _).symm))
  have hmem':Ψ q∈Subtype.val '' H.actualExteriorSectionComponent x:=hmem
  obtain ⟨_,⟨a,_,rfl⟩,haq⟩:=hmem
  obtain ⟨y,hy⟩:=(show a.val.val∈range H.cut.inclusion from a.property)
  have hY:Ψ q=H.cut.inclusion y:=haq.symm.trans hy.symm
  have hD':ContDiffAt ℝ (1+1) (extChartAt STModel (H.cut.inclusion y) ∘ Ψ) q:=by rwa [←hY]
  have hi':Injective (fderiv ℝ (extChartAt STModel (H.cut.inclusion y) ∘ Ψ) q):=by rwa [←hY]
  have hv':fderiv ℝ (extChartAt STModel (H.cut.inclusion y) ∘ Ψ) q (0,(0,1))=n:=by rw [←hY];rfl
  have hn':chartB (coordTensor H.g (H.cut.inclusion y)) (extChartAt STModel (H.cut.inclusion y) (H.cut.inclusion y)) n n=0:=by rwa [←hY]
  constructor
  · exact H.original_selected_true_null_tube_constructs_its_actual_affine_slice_height_germ_from_the_original_spacelike_cut_itself
      x κ hκ Ψ rb rr q hΨ hr hmem' y hY hD' n hv' hne hn'
  · intro R e he
    let b:=(-u) • e
    let speed:=(horizonGraphHeightVector e R.h z).2
    let v:RealAffineTerminalTubeParameters:=(1/P,(b,P*speed+κ q.1*u))
    have hb:‖b‖=u:=by simp only [b,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hu,he,mul_one]
    have hpos:=H.every_actual_selected_affine_slice_height_germ_has_strictly_spacelike_original_reconstructed_tangent_for_the_same_g_and_cut
      x κ hκ Ψ rb rr q hΨ hr hmem' y hY hD' hi' n hne hn' R e
    rw [←hY] at hpos
    change 0<chartB (coordTensor H.g p) (d p) (j v) (j v) at hpos
    rw [horizon_tube_velocity_decomposes_slots j v] at hpos
    apply actual_positive_metric_on_the_reconstructed_graph_direction_and_the_original_canonical_metric_slots_give_one_C30R_lower_height_slope
      (coordTensor H.g p) (d p) n t (j (horizonTubeB b)) P α (κ q.1) u speed C hP ha hC (chartB_symm H.g H.lorentz p _) hnn (hnb b) hnt
    · rw [hPu];exact hss
    · rw [hPu,←hb];exact hm b
    · rw [←hb];exact hbb b
    · exact hpos
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_selected_infinite_affine_slice_gets_its_height_germ_and_uniform_lower_slope_from_its_actual_terminal_tube_columns
