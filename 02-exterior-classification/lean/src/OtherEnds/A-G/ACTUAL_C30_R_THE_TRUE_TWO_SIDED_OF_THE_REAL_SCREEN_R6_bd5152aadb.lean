import TOD6_OTHER_END_ACTUAL_C30R_THE_JOINT_POSITIVE_NATIVE_AFFINE_TIME_ADMITS_ITS_OWN_SMOOTH_FIBERWISE_TWO_SIDED_INVERSE_WITHOUT_ASSUMING_A_MAXIMAL_RAY_OR_COMPLETE_AFFINE_PARAMETER_R3
import TOD6_OTHER_END_ACTUAL_C30R_ONE_NATIVE_SMOOTH_GENERATOR_NONAFFINITY_PRODUCES_A_JOINT_ALL_ORDERS_POSITIVE_AFFINE_CLOCK_ON_ITS_TRUE_NEARBY_GENERATOR_LABELS_R2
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

theorem actual_original_joint_affine_inverse_owns_the_reciprocal_vertical_velocity_of_its_same_true_clock
    {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (r a:ℝ×Y→ℝ) (u:Y×ℝ→ℝ) (uc:ContDiffAt ℝ ∞ u (0,0))
    (u0:u (0,0)=0) (right:∀ᶠ s in 𝓝 (0:Y×ℝ),r (u s,s.1)=s.2)
    (rate:∀ᶠ z in 𝓝 (0:ℝ×Y),HasDerivAt (fun t=>r (t,z.2)) (a z) z.1∧0<a z):
    ∀ᶠ s in 𝓝 (0:Y×ℝ),HasDerivAt (fun t=>u (s.1,t)) (a (u s,s.1))⁻¹ s.2 ∧ 0<(a (u s,s.1))⁻¹:=by
  have C:ContinuousAt (fun s:Y×ℝ=>(u s,s.1)) (0,0):=uc.continuousAt.prodMk continuousAt_fst
  have near:=C.tendsto.eventually (show ∀ᶠ z in 𝓝 (u (0,0),(0:Y)),HasDerivAt (fun t=>r (t,z.2)) (a z) z.1 ∧ 0<a z from by rw [u0];exact rate)
  have diff:∀ᶠ s in 𝓝 (0:Y×ℝ),DifferentiableAt ℝ u s:=
    ((uc.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)).mono (fun _ c=>c.differentiableAt (by simp))
  filter_upwards [near,diff,eventually_eventually_nhds.mpr right] with s jet du ri
  have df:HasDerivAt (fun t=>u (s.1,t)) (fderiv ℝ u s (0,1)) s.2:=
    du.hasFDerivAt.comp_hasDerivAt s.2 ((hasDerivAt_const (s.2:ℝ) s.1).prodMk (hasDerivAt_id' s.2))
  have atS:(fun t:ℝ=>r (u (s.1,t),s.1))=ᶠ[𝓝 s.2] (fun t=>t):=
    ((continuous_const.prodMk continuous_id).continuousAt (x:=s.2)).tendsto.eventually ri
  have chain:HasDerivAt (fun t=>r (u (s.1,t),s.1)) (a (u s,s.1)*(fderiv ℝ u s (0,1))) s.2:=by
    have hj:HasDerivAt (fun t:ℝ=>r (t,s.1)) (a (u s,s.1)) (u s):=jet.1
    exact hj.comp s.2 df
  have eq:(1:ℝ)=a (u s,s.1)*(fderiv ℝ u s (0,1)):=
    (hasDerivAt_id' s.2).unique (chain.congr_of_eventuallyEq atS.symm)
  have ah:a (u s,s.1)≠0:=jet.2.ne'
  have iu:fderiv ℝ u s (0,1)=(a (u s,s.1))⁻¹:=by field_simp; nlinarith
  exact ⟨iu ▸ df,inv_pos.mpr jet.2⟩
end
end EMClassification
#print axioms EMClassification.actual_original_joint_affine_inverse_owns_the_reciprocal_vertical_velocity_of_its_same_true_clock
