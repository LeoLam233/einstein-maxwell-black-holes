import TOD4_TOD5_S1_ACTUAL_LOCAL_SMOOTH_INWARD_VECTOR_HAS_ITS_OWN_TRUE_FLOW_BOX
import TOD6_HORIZON_ACTUAL_CORNER_GAMMA_LOCAL_SMOOTH_EXTENSION_R2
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

theorem a_smooth_two_dimensional_native_corner_field_and_its_actual_geometry_own_a_uniform_joint_flow_staying_in_the_same_germ_for_all_initial_labels_and_both_small_times
    {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F:E→E) (z:E) (A:Set E) (hq:∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ F y ∧ y∈A):
    ∃δ>0,∃ψ:E×ℝ→E,∀x∈ball z δ, ψ (x,0)=x ∧ ∀t∈Ioo (-δ) δ,
      ψ (x,t)∈A ∧ ContDiffAt ℝ ∞ ψ (x,t) ∧ HasDerivAt (fun v:ℝ=>ψ (x,v)) (F (ψ (x,t))) t:=by
  obtain ⟨R,hR,inside⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hq
  let χ:ContDiffBump z:=⟨R/2,R,by positivity,by linarith⟩
  let G:=fun y=>χ y • F y
  have ts:tsupport (χ:E→ℝ)=closedBall z R:=χ.tsupport_eq
  have supp:support G⊆closedBall z R:=by
    intro y hy;rw [←ts]
    exact subset_tsupport χ (fun v=>hy (by change χ y • F y=0;rw [v,zero_smul]))
  have gs:ContDiff ℝ ∞ G:=nullArea_contDiff_of_support_inside isClosed_closedBall (Subset.rfl:closedBall z R⊆closedBall z R) supp (fun y hy=>χ.contDiff.contDiffAt.smul (inside hy).1)
  obtain ⟨U,τ,ψ,W,op,zu,tp,start,jet,wo,zW,wsub,sm⟩:=Tod4.actualS1_smooth_native_inward_direction_field_owns_its_true_local_flow G gs z
  have eq0:ψ (z,0)=z:=start z zu
  have sc:ContinuousAt ψ (z,0):=(sm.contDiffAt (wo.mem_nhds zW)).continuousAt
  have close:∀ᶠ h in 𝓝 (z,(0:ℝ)),ψ h∈closedBall z (R/2):=sc.eventually (eq0.symm ▸ closedBall_mem_nhds z (half_pos hR))
  have all:∀ᶠ h in 𝓝 (z,(0:ℝ)),h∈W ∧ ψ h∈closedBall z (R/2):=Filter.Eventually.and (show ∀ᶠ h in 𝓝 (z,(0:ℝ)),h∈W from wo.mem_nhds zW) close
  obtain ⟨d,hd,ballSub⟩:=Metric.nhds_basis_ball.mem_iff.mp all
  have hPair{x:E}{t:ℝ}(hx:x∈ball z d)(ht:t∈Ioo (-d) d): (x,t)∈ball (z,(0:ℝ)) d:=by
    change max (dist x z) (dist t 0)<d
    exact max_lt_iff.mpr ⟨hx,by rwa [Real.dist_eq,sub_zero,abs_lt]⟩
  have at0:(0:ℝ)∈Ioo (-d) d:=⟨neg_lt_zero.mpr hd,hd⟩
  refine ⟨d,hd,ψ,?_⟩
  intro x hx
  have first:x∈U:=(wsub (ballSub (hPair hx at0)).1).1
  refine ⟨start x first,?_⟩
  intro t ht
  obtain ⟨vw,small⟩:=ballSub (hPair hx ht)
  have gg:G (ψ (x,t))=F (ψ (x,t)):=by change χ (ψ (x,t)) • F (ψ (x,t))=_;rw [χ.one_of_mem_closedBall small,one_smul]
  exact ⟨(inside ((closedBall_subset_closedBall (half_le_self hR.le)) small)).2,sm.contDiffAt (wo.mem_nhds vw),gg ▸ jet x first t (wsub vw).2⟩
end
end EMClassification
#print axioms EMClassification.a_smooth_two_dimensional_native_corner_field_and_its_actual_geometry_own_a_uniform_joint_flow_staying_in_the_same_germ_for_all_initial_labels_and_both_small_times
