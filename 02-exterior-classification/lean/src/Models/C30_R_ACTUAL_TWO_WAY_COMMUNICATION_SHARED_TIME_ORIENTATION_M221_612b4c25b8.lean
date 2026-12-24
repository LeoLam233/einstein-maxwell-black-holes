import TOD2_FORWARD_KN_ACTUAL_THE_SMALL_ORIGINAL_RADIAL_REGION_HAS_ONE_FUTURE_SIGN_ON_THE_WHOLE_PHYSICAL_TIMELIKE_CONE_EVEN_WHEN_THE_STATIONARY_GENERATOR_IS_SPACELIKE_M77
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_TIME_ORIENTATION_PAIRS_CONTINUOUSLY_WITH_THE_REAL_RADIAL_COVECTOR_FROM_ITS_GENUINE_C_ONE_POTENTIAL_WITHOUT_ANOTHER_OBSERVER_OR_VELOCITY_BOUND_M77
import TOD6_OTHER_END_ACTUAL_THE_TRUE_SELECTED_AF_LINE_IN_BOTH_TIME_DIRECTIONS_EXCLUDES_AN_INTERIOR_LOW_SIDE_FOR_A_PHYSICAL_LEVEL_BAND_WITH_EITHER_TIME_ORIENTATION_R3
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! At a supposed low event retain only the local time orientation of its gradient.
A smooth scalar cutoff already vanishes before the gradient is allowed to go null.
The resulting globally differentiable potential is nondecreasing on all future
timelike vectors, or nonincreasing on all of them. The original two-way DOC
excludes either sign, including finite timelike chains with corners. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_two_way_DOC_excludes_any_low_scalar_region_with_timelike_physical_gradient_without_a_connected_shell_or_a_common_time_orientation_on_different_parts_of_the_low_region
    (H:ClassificationInput (M:=M) (S:=S)) (x:SpaceModel) (hx:H.R<‖x‖)
    (P:M→ℝ) (r:ℝ) (sc:ContMDiffOn STModel RModel 1 P H.outside)
    (high:∀t,r≤P (H.flow.eval t (H.selectedEnd.ι x)))
    (physical:∀z∈H.outside,P z<r→∃w:TVec z,
      (∀v,(show ℝ from mfderiv STModel RModel P z v)=H.g z w v) ∧ H.g z w w<0):
    ∀q∈H.outside,r≤P q:=by
  classical
  intro q hq
  by_contra! low
  let s:ℝ:=(P q+r)/2
  have qs:P q<s:=by dsimp [s];linarith
  have sr:s<r:=by dsimp [s];linarith
  let L: (z:M)→TVec z→L[ℝ]ℝ:=fun z=>mfderiv STModel RModel P z
  let η:M→ℝ:=fun z=>L z (H.timeDirection z)
  have ηc:ContinuousOn η H.outside:=
    kn_actual_the_single_original_time_orientation_applied_to_the_differential_of_a_C_one_scalar_is_continuous_on_its_entire_original_open_domain H _ H.actualOutside_isOpen P sc
  have dP(z:M)(hz:z∈H.outside):MDifferentiableAt STModel RModel P z:=
    (sc.contMDiffAt (H.actualOutside_isOpen.mem_nhds hz)).mdifferentiableAt (by norm_num)
  let F:ℝ→ℝ:=fun t=>Real.smoothTransition ((t-P q)/(s-P q))-1
  have fc:ContDiff ℝ ∞ F:=(Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub (contDiff_const (c:=P q))).div_const (s-P q))).sub contDiff_const
  have fm:Monotone F:=fun u v uv=>sub_le_sub_right (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right uv _) (sub_pos.mpr qs).le)) _
  have fzero(t:ℝ)(ht:s≤t):F t=0:=by
    have h:1≤(t-P q)/(s-P q):=(one_le_div (sub_pos.mpr qs)).mpr (sub_le_sub_right ht _)
    change Real.smoothTransition _ - 1=0
    rw [Real.smoothTransition.one_of_one_le h,sub_self]
  have fq:F (P q)= -1:=by
    simp only [F,sub_self,zero_div,Real.smoothTransition.zero_of_nonpos (le_refl (0:ℝ)),zero_sub]
  let Q:M→ℝ:=fun y=>if (0<η y ↔ 0<η q) then F (P y) else 0
  have Qq:Q q= -1:=by simpa only [Q,iff_self,ite_true] using fq
  have Qfar(t:ℝ):Q (H.flow.eval t (H.selectedEnd.ι x))=0:=by
    simp only [Q,fzero _ (sr.le.trans (high t)),ite_self]
  have priced(z:M)(hz:z∈H.outside):
      MDifferentiableAt STModel RModel Q z ∧
      ∀v,FutureTimelike H.g H.timeDirection z v→
        (0<η q→0≤(show ℝ from mfderiv STModel RModel Q z v)) ∧
        (¬0<η q→(show ℝ from mfderiv STModel RModel Q z v)≤0):=by
    have zeroCase (zg:Q=ᶠ[𝓝 z](fun _=>0)):
        MDifferentiableAt STModel RModel Q z ∧
        ∀v,FutureTimelike H.g H.timeDirection z v→
          (0<η q→0≤(show ℝ from mfderiv STModel RModel Q z v)) ∧
          (¬0<η q→(show ℝ from mfderiv STModel RModel Q z v)≤0):=by
      have d0:MDifferentiableAt STModel RModel (fun _:M=>(0:ℝ)) z:=
        (contMDiffAt_const (c:=(0:ℝ)) (n:=1)).mdifferentiableAt (by norm_num)
      refine ⟨?_,?_⟩
      · exact d0.congr_of_eventuallyEq zg
      · intro v _
        have j:=zg.mfderiv_eq (I:=STModel) (I':=RModel)
        rw [mfderiv_const] at j
        have jv:(show ℝ from mfderiv STModel RModel Q z v)=0:=
          congrArg (fun T:TVec z→L[ℝ]ℝ=>T v) j
        exact ⟨fun _=>jv.ge,fun _=>jv.le⟩
    by_cases above:s<P z
    · apply zeroCase
      filter_upwards [(dP z hz).continuousAt.eventually (Ioi_mem_nhds above)] with y hy
      simp only [Q,fzero _ (le_of_lt hy),ite_self]
    have below:P z<r:=(le_of_not_gt above).trans_lt sr
    have pt:Set.Subsingleton ({z}:Set M):=subsingleton_singleton
    have sub:({z}:Set M)⊆H.outside:=singleton_subset_iff.mpr hz
    have sign:=kn_actual_on_a_connected_genuine_spacetime_band_one_signed_native_timelike_gradient_suffices_to_fix_the_entire_original_future_cone_globally_without_identifying_the_stationary_time_field_with_its_orientation
      H {z} pt.isPreconnected L (ηc.mono sub)
      (fun y hy=>by obtain rfl:=mem_singleton_iff.mp hy;exact physical y hz below)
    have observer:FutureTimelike H.g H.timeDirection z (H.timeDirection z):=
      ⟨H.timelike_direction z,H.timelike_direction z⟩
    have cone: (0<η z ∧ ∀v,FutureTimelike H.g H.timeDirection z v→0≤L z v) ∨
        (η z<0 ∧ ∀v,FutureTimelike H.g H.timeDirection z v→L z v≤0):=by
      rcases sign with h|h
      · exact Or.inl ⟨h z (mem_singleton _) _ observer,fun v hv=>(h z (mem_singleton _) v hv).le⟩
      · exact Or.inr ⟨h z (mem_singleton _) _ observer,fun v hv=>(h z (mem_singleton _) v hv).le⟩
    have persist:∀ᶠ y in 𝓝 z,(0<η y ↔ 0<η z):=by
      have hc:ContinuousAt η z:=ηc.continuousAt (H.actualOutside_isOpen.mem_nhds hz)
      rcases cone with cp|cn
      · filter_upwards [hc.eventually (Ioi_mem_nhds cp.1)] with y hy
        exact ⟨fun _=>cp.1,fun _=>hy⟩
      · filter_upwards [hc.eventually (Iio_mem_nhds cn.1)] with y hy
        exact ⟨fun h=>False.elim (not_lt_of_ge (le_of_lt hy) h),fun h=>False.elim (not_lt_of_ge cn.1.le h)⟩
    by_cases active:(0<η z ↔ 0<η q)
    · have eq:Q=ᶠ[𝓝 z](F∘P):=by
        filter_upwards [persist] with y hy
        exact ite_eq_left (hy.trans active)
      have df:DifferentiableAt ℝ F (P z):=fc.differentiable (by simp) _
      have dm:MDifferentiableAt RModel RModel F (P z):=mdifferentiableAt_iff_differentiableAt.mpr df
      have compd:MDifferentiableAt STModel RModel (F∘P) z:=dm.comp z (dP z hz)
      refine ⟨?_,?_⟩
      · exact compd.congr_of_eventuallyEq eq
      · intro v hv
        have calcQ:(show ℝ from mfderiv STModel RModel Q z v)=deriv F (P z)*L z v:=by
          have j:=eq.mfderiv_eq (I:=STModel) (I':=RModel)
          have chain:=mfderiv_comp z dm (dP z hz)
          rw [mfderiv_eq_fderiv] at chain
          calc
            _ = (show ℝ from mfderiv STModel RModel (F∘P) z v) :=
              congrArg (fun T:TVec z→L[ℝ]ℝ=>T v) j
            _ = fderiv ℝ F (P z) (L z v) :=
              congrArg (fun T:TVec z→L[ℝ]ℝ=>T v) chain
            _ = _ := by
              rw [df.hasDerivAt.hasFDerivAt.fderiv]
              change L z v*deriv F (P z)=_
              exact mul_comm _ _
        rw [calcQ]
        have fd:0≤deriv F (P z):=fm.deriv_nonneg
        rcases cone with up|dn
        · exact ⟨fun _=>mul_nonneg fd (up.2 _ hv),fun h=>False.elim (h (active.mp up.1))⟩
        · exact ⟨fun h=>False.elim (not_lt_of_ge dn.1.le (active.mpr h)),fun _=>mul_nonpos_of_nonneg_of_nonpos fd (dn.2 _ hv)⟩
    · apply zeroCase
      filter_upwards [persist] with y hy
      exact ite_eq_right (fun a=>active (hy.symm.trans a))
  have dir:
      (∀z∈H.outside,Q z∈Ioo (-2:ℝ) 2→∀v,FutureTimelike H.g H.timeDirection z v→0≤(show ℝ from mfderiv STModel RModel Q z v)) ∨
      (∀z∈H.outside,Q z∈Ioo (-2:ℝ) 2→∀v,FutureTimelike H.g H.timeDirection z v→(show ℝ from mfderiv STModel RModel Q z v)≤0):=by
    by_cases h:0<η q
    · exact .inl (fun z hz _ v hv=>((priced z hz).2 v hv).1 h)
    · exact .inr (fun z hz _ v hv=>((priced z hz).2 v hv).2 h)
  have bound:=H.the_original_two_way_far_line_propagates_its_high_scalar_side_throughout_the_DOC_for_either_uniform_orientation_of_one_true_timelike_band
    x hx Q (l:=-2) (s:=-(1/2:ℝ)) (r:=2) (by norm_num) (by norm_num)
    (fun z hz=>(priced z hz).1) (fun t=>by rw [Qfar];norm_num) dir q hq
  rw [Qq] at bound
  norm_num at bound

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_two_way_DOC_excludes_any_low_scalar_region_with_timelike_physical_gradient_without_a_connected_shell_or_a_common_time_orientation_on_different_parts_of_the_low_region
