import TOD6_OTHER_END_ACTUAL_A_TRUE_SMOOTH_OUTWARD_GENERATOR_WITH_POSITIVE_DERIVATIVE_OF_THE_SAME_CORNER_GAP_HAS_A_JOINT_LOCAL_FLOW_WHOSE_TIME_SIGN_IS_EXACTLY_THE_GAP_SIGN_AT_EVERY_ACTUAL_LIP_START_R2
import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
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

theorem a_genuine_smooth_cut_reading_with_positive_axial_derivative_has_a_smooth_root_and_its_start_value_has_the_exact_opposite_sign_on_the_whole_nearby_label_germ
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F:E×ℝ→ℝ) (p:E) (d:ContDiffAt ℝ ∞ F (p,0)) (f0:F (p,0)=0)
    (up:0<fderiv ℝ F (p,0) (0,1)):
    ∃T:E→ℝ,T p=0 ∧ ContDiffAt ℝ ∞ T p ∧
      (∀ᶠ a in 𝓝 (p,(0:ℝ)),F a=0 ↔ a.2=T a.1) ∧
      ∀ᶠ y in 𝓝 p,F (y,T y)=0 ∧
        (0≤T y ↔ F (y,0)≤0) ∧ (T y=0 ↔ F (y,0)=0):=by
  let S:Set (E×ℝ):={a|F a=0}
  have read:∀ᶠ a in 𝓝 (p,(0:ℝ)),a∈S ↔ F a=0:=Filter.Eventually.of_forall (fun _=>Iff.rfl)
  obtain ⟨T,tp,ts,root⟩:=a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates S p 0 F d f0 up.ne' read
  have tx:Tendsto (fun y:E=>(y,T y)) (𝓝 p) (𝓝 (p,(0:ℝ))):=by simpa only [id_eq,tp] using (continuousAt_id.prodMk ts.continuousAt).tendsto
  have value:∀ᶠ y in 𝓝 p,F (y,T y)=0:=(tx.eventually root).mono (fun _ v=>v.mpr rfl)
  have c1:ContDiffAt ℝ 1 F (p,0):=d.of_le (by simp)
  have der:ContinuousAt (fun a:E×ℝ=>fderiv ℝ F a (0,1)) (p,0):=(c1.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const
  have near:∀ᶠ a in 𝓝 (p,(0:ℝ)),DifferentiableAt ℝ F a ∧ 0<fderiv ℝ F a (0,1):=((c1.eventually (by simp)).mono (fun _ c=>c.differentiableAt (by simp))).and (der.eventually (Ioi_mem_nhds up))
  obtain ⟨r,rp,box⟩:=Metric.nhds_basis_ball.mem_iff.mp near
  let I:=Ioo (-r) r
  have iz:(0:ℝ)∈I:=⟨neg_lt_zero.mpr rp,rp⟩
  have out:Tendsto T (𝓝 p) (𝓝 0):=by simpa only [tp] using ts.continuousAt.tendsto
  refine ⟨T,tp,ts,root,?_⟩
  filter_upwards [ball_mem_nhds p rp,out.eventually (isOpen_Ioo.mem_nhds iz),value] with y hy ty done
  let f:=fun s:ℝ=>F (y,s)
  have inside(s:ℝ)(hs:s∈I):(y,s)∈ball (p,(0:ℝ)) r:=by
    change max (dist y p) (dist s 0)<r
    exact max_lt_iff.mpr ⟨hy,by rwa [Real.dist_eq,sub_zero,abs_lt]⟩
  have v(s:ℝ)(hs:s∈I):HasDerivAt f (fderiv ℝ F (y,s) (0,1)) s:=(box (inside s hs)).1.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
  have strict:StrictMonoOn f I:=by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro s hs;exact (v s hs).continuousAt.continuousWithinAt
    · intro s hs
      have good:s∈I:=interior_subset hs
      rw [(v s good).deriv];exact (box (inside s good)).2
  have zero:f (T y)=0:=done
  refine ⟨done,?_,?_⟩
  · change 0≤T y ↔ f 0≤0
    calc
      0≤T y ↔ f 0≤f (T y):=(strict.le_iff_le iz ty).symm
      _ ↔ f 0≤0:=by rw [zero]
  · constructor
    · intro h;exact (congrArg f h).symm.trans zero
    · intro h;exact strict.injOn ty iz (zero.trans h.symm)
end
end EMClassification
#print axioms EMClassification.a_genuine_smooth_cut_reading_with_positive_axial_derivative_has_a_smooth_root_and_its_start_value_has_the_exact_opposite_sign_on_the_whole_nearby_label_germ
