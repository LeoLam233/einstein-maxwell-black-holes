import TOD2_REALIZATION_ACTUAL_INTERPOLATED_NATIVE_OBSERVERS_SAME_FUTURE_R2
import TOD2_REALIZATION_ACTUAL_WROTE_TANGENT_BY_TRUE_SHORT_CURVE_R4

/-! A genuinely temporally defined embedded hypersurface has
positive induced physical metric, using the same ambient cone. -/
namespace EMClassification.ConverseGlue
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
local notation "E" => SpaceTimeModel

theorem original_positive_future_clock_has_positive_kernel
    (g:E→L[ℝ]E→L[ℝ]ℝ) (A:E≃L[ℝ]E)
    (R:∀u v,g u v= -(A u 0*A v 0)+∑j:Ix3,A u j.succ*A v j.succ)
    (V:E) (V0:g V V<0) (l:E→L[ℝ]ℝ)
    (T:∀z,g z z≤0→g z V<0→0<l z) :
    ∀z,z≠0→l z=0→0<g z z := by
  obtain ⟨m,M,MP⟩:=actual_same_lorentz_form_positive_clock_from_negative_native_observer g A R V V0
  have sym (u v:E) : g u v=g v u := by
    rw [R u v,R v u]
    simp only [mul_comm]
  have K:=(actual_clock_positive_kernel_and_nondual_negative_line_are_lorentz g m V V0 M sym MP).2
  intro z z0 Z
  by_contra! C
  have N : m z≠0:=fun h=>(not_lt_of_ge C) (MP z h z0)
  rcases lt_or_gt_of_ne N with h|h
  · have C' : g (-z) (-z)≤0:=by simpa only [map_neg,neg_apply,neg_neg] using C
    have h' : 0<m (-z):=by simpa only [map_neg] using neg_pos.mpr h
    have F:=T (-z) C' ((K (-z) (neg_ne_zero.mpr z0) C').mpr h')
    rw [map_neg,Z,neg_zero] at F
    exact (lt_irrefl _ F)
  · exact (ne_of_gt (T z C ((K z z0 C).mpr h))) Z

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M]
  [ChartedSpace SpaceModel S]

theorem original_cut_same_temporal_level_is_spacelike
    (j:S→M) (g:MetricField M) (V:(x:M)→TVec x)
    (L:LorentzSignature g) (V0:∀x,g x (V x) (V x)<0)
    (J:ContMDiff CutModel STModel ∞ j)
    (J₁:∀x,Injective (mfderiv CutModel STModel j x))
    (τ:M→ℝ) (c:ℝ) (T₀:∀x,τ (j x)=c)
    (Td:∀x,MDifferentiableAt STModel RModel τ (j x))
    (T:∀x u,FutureCausal g V (j x) u→0<(show ℝ from mfderiv STModel RModel τ (j x) u)) :
    Spacelike g j := by
  intro x u U
  let z:E:=mfderiv CutModel STModel j x u
  have Z:z≠0:=by
    intro h
    apply U
    apply J₁ x
    exact h.trans (map_zero _).symm
  let l:E→L[ℝ]ℝ:=mfderiv STModel RModel τ (j x)
  have q : τ∘j=(fun _ : S=>c):=funext T₀
  have d : MDifferentiableAt CutModel STModel j x:=J.contMDiffAt.mdifferentiableAt (by simp)
  have lz : l z=0 := by
    have H:=mfderiv_comp_apply x (Td x) d u
    rw [q,mfderiv_const,zero_apply] at H
    exact H.symm
  obtain ⟨A,R⟩:=L (j x)
  exact original_positive_future_clock_has_positive_kernel (g (j x)) A R (V (j x))
    (V0 (j x)) l (fun w hw hf=>T x w ⟨hw,hf⟩) z Z lz

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_positive_future_clock_has_positive_kernel
#print axioms EMClassification.ConverseGlue.original_cut_same_temporal_level_is_spacelike
