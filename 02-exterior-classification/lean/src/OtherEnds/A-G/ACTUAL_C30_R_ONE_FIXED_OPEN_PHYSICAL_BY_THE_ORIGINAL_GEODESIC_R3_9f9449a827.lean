import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_TWO_SIDED_LOCAL_AFFINE_INVERSE_OWNS_ITS_RECIPROCAL_POSITIVE_NATIVE_VELOCITY_THROUGHOUT_ONE_FIXED_OPEN_NEIGHBORHOOD_OF_THE_REAL_SCREEN_R6
import TOD6_OTHER_END_ACTUAL_C30R_A_NATIVE_FIXED_ANGLE_HORIZON_LINE_WITH_ITS_OWN_PHYSICAL_NONAFFINITY_HAS_ONE_CENTERED_AFFINE_CLOCK_AND_AN_EXACT_TWO_SIDED_INVERSE_ON_THE_ENTIRE_ORIGINAL_SUBINTERVAL_R2
import TOD6_ACTUAL_STATIONARY_EXP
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

theorem ClassificationInput.the_actual_clock_and_rate_of_the_native_geodesic_are_jointly_smooth_at_every_point_of_one_common_open_room_not_merely_at_its_center
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)
    (j v:(ℝ×(ℝ×ℝ))→SpaceTimeModel) (κ:(ℝ×(ℝ×ℝ))→ℝ)
    (ks:∀ᶠ z in 𝓝 0,ContDiffAt ℝ ∞ κ z)
    (jets:∀ᶠ z in 𝓝 (0:ℝ×(ℝ×ℝ)),j z∈(extChartAt STModel p).target ∧
        HasDerivAt (fun u=>j (u,z.2)) (v z) z.1 ∧
        HasDerivAt (fun u=>v (u,z.2)) (κ z • v z-chartGamma (coordTensor H.g p) (j z) (v z) (v z)) z.1):
    ∃ (r a:(ℝ×(ℝ×ℝ))→ℝ) (ψ:(ℝ×ℝ)×ℝ→ℝ),
      ContDiffAt ℝ ∞ r 0 ∧ ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧
      (∀ᶠ z in 𝓝 (0:ℝ×(ℝ×ℝ)),ContDiffAt ℝ ∞ r z ∧ ContDiffAt ℝ ∞ a z) ∧
      (∀ᶠ y in 𝓝 (0:ℝ×ℝ),r (0,y)=0 ∧ a (0,y)=1) ∧
      (∀ᶠ s in 𝓝 (0:(ℝ×ℝ)×ℝ),r (ψ s,s.1)=s.2) ∧
      (∀ᶠ z in 𝓝 (0:ℝ×(ℝ×ℝ)),ψ (z.2,r z)=z.1) ∧
      ∀ᶠ s in 𝓝 (0:(ℝ×ℝ)×ℝ),0<a (ψ s,s.1) ∧
         H.GeoAt (fun t=>phaseOut p (j (ψ (s.1,t),s.1),(a (ψ (s.1,t),s.1))⁻¹ • v (ψ (s.1,t),s.1))) s.2:=by
  obtain ⟨r,a,cal,jet⟩:=actual_smooth_native_nonaffinity_pays_its_own_jointly_smooth_calibrated_positive_affine_clock κ ks
  have base:=jet.self_of_nhds
  obtain ⟨ψ,ψ0,ψs,right,left⟩:=actual_local_affine_reading_with_a_true_positive_clock_rate_produces_one_joint_smooth_two_sided_inverse
    r base.1 (cal.self_of_nhds).1 base.2.2.2.1 base.2.2.1
  have inv:=actual_original_joint_affine_inverse_owns_the_reciprocal_vertical_velocity_of_its_same_true_clock r a ψ
    ψs ψ0 right (jet.mono (fun z e=>⟨e.2.2.2.1,e.2.2.1⟩))
  let L:=fun s:(ℝ×ℝ)×ℝ=>(ψ s,s.1)
  have tend:Tendsto L (𝓝 0) (𝓝 0):=by
    have c:ContinuousAt L 0:=ψs.continuousAt.prodMk continuousAt_fst
    have z:L 0=0:=Prod.ext ψ0 rfl
    exact z ▸ c.tendsto
  refine ⟨r,a,ψ,base.1,base.2.1,ψs,jet.mono (fun _ h=>⟨h.1,h.2.1⟩),cal,right,left,?_⟩
  filter_upwards [inv,tend.eventually jet,tend.eventually jets] with s dif dr dx
  let X:=fun t:ℝ=>j (ψ (s.1,t),s.1)
  let V:=fun t:ℝ=>(a (ψ (s.1,t),s.1))⁻¹ • v (ψ (s.1,t),s.1)
  have sol:=the_two_true_native_jets_of_a_horizon_line_with_its_own_scalar_nonaffinity_cancel_exactly_after_the_real_affine_clock_change
    (coordTensor H.g p) (fun t=>κ (t,s.1)) (fun t=>j (t,s.1)) (fun t=>v (t,s.1))
    (fun t=>a (t,s.1)) (fun t=>ψ (s.1,t)) s.2 dr.2.2.1 dif.1 dr.2.2.2.2 dx.2.1 dx.2.2
  refine ⟨dr.2.2.1,?_⟩
  apply ClassificationInput.geoAt_out dx.1
  have pair:=sol.1.prodMk sol.2
  have field:geodesicField (coordTensor H.g p) (X s.2,V s.2)=
     (V s.2,-chartGamma (coordTensor H.g p) (X s.2) (V s.2) (V s.2)):=
    Prod.ext rfl (chartGamma_geodesic _ _ _)
  rw [field];exact pair
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_clock_and_rate_of_the_native_geodesic_are_jointly_smooth_at_every_point_of_one_common_open_room_not_merely_at_its_center
