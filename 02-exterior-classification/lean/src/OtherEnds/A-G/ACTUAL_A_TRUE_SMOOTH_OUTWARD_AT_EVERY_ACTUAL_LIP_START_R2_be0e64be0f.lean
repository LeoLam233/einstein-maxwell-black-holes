import TOD6_OTHER_END_ACTUAL_ANY_ACTUAL_SMOOTH_ANGULAR_FIELD_ON_ONE_TRUE_SELECTED_CORNER_ROOM_OWNS_A_JOINT_LOCAL_FLOW_ON_A_SINGLE_OPEN_BOX_REMAINING_IN_THE_SAME_GEOMETRIC_GERM_R2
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

theorem a_uniform_true_local_generator_flow_with_positive_derivative_of_the_same_height_gap_enters_the_selected_open_side_for_positive_times_and_leaves_it_for_negative_times_at_every_lip_start
    {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X:E→E) (q:E→ℝ) (z:E)
    (field:∀ᶠ x in 𝓝 z,ContDiffAt ℝ ∞ X x)
    (gap:ContDiffAt ℝ 1 q z) (sign:0<fderiv ℝ q z (X z)):
    ∃d>0,∃P:E×ℝ→E,∀x∈ball z d,P (x,0)=x ∧
      (∀t∈Ioo (-d) d,ContDiffAt ℝ ∞ P (x,t) ∧ HasDerivAt (fun s:ℝ=>P (x,s)) (X (P (x,t))) t) ∧
      StrictMonoOn (fun t:ℝ=>q (P (x,t))) (Ioo (-d) d) ∧
      (q x=0→∀t∈Ioo (-d) d,(0<q (P (x,t)) ↔ 0<t) ∧ (q (P (x,t))=0 ↔ t=0)):=by
  let A:Set E:={x|DifferentiableAt ℝ q x ∧ 0<fderiv ℝ q x (X x)}
  have val:ContinuousAt (fun x=>fderiv ℝ q x (X x)) z:=(gap.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply field.self_of_nhds.continuousAt
  have dj:∀ᶠ x in 𝓝 z,DifferentiableAt ℝ q x:=(gap.eventually (by simp)).mono (fun _ h=>h.differentiableAt (by simp))
  have Aall:∀ᶠ x in 𝓝 z,x∈A:=dj.and (val.eventually (Ioi_mem_nhds sign))
  obtain ⟨d,dp,P,reg⟩:=a_smooth_two_dimensional_native_corner_field_and_its_actual_geometry_own_a_uniform_joint_flow_staying_in_the_same_germ_for_all_initial_labels_and_both_small_times X z A (field.and Aall)
  have zt:(0:ℝ)∈Ioo (-d) d:=⟨neg_lt_zero.mpr dp,dp⟩
  refine ⟨d,dp,P,?_⟩
  intro x hx
  obtain ⟨at0,clock⟩:=reg x hx
  let r:=fun t:ℝ=>q (P (x,t))
  have v(t:ℝ)(ht:t∈Ioo (-d) d):HasDerivAt r (fderiv ℝ q (P (x,t)) (X (P (x,t)))) t:=(clock t ht).1.1.hasFDerivAt.comp_hasDerivAt t (clock t ht).2.2
  have strict:StrictMonoOn r (Ioo (-d) d):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro t ht
      exact (v t ht).continuousAt.continuousWithinAt
    · intro t ht
      have mem:t∈Ioo (-d) d:=interior_subset ht
      rw [(v t mem).deriv]
      exact (clock t mem).1.2
  refine ⟨at0,fun t ht=>(clock t ht).2,strict,?_⟩
  intro hit t ht
  have r0:r 0=0:=by change q (P (x,0))=0;rw [at0,hit]
  change (0<r t ↔ 0<t) ∧ (r t=0 ↔ t=0)
  constructor
  · calc
      (0<r t) ↔ r 0<r t:=by rw [r0]
      _ ↔ 0<t:=strict.lt_iff_lt zt ht
  · constructor
    · intro zero;exact strict.injOn ht zt (zero.trans r0.symm)
    · rintro rfl;exact r0
end
end EMClassification
#print axioms EMClassification.a_uniform_true_local_generator_flow_with_positive_derivative_of_the_same_height_gap_enters_the_selected_open_side_for_positive_times_and_leaves_it_for_negative_times_at_every_lip_start
