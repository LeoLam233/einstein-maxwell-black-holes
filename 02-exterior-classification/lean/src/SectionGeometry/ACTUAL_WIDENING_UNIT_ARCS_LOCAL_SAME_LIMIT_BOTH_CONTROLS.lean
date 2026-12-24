import TOD4_S1_ACTUAL_WIDER_OBSERVER_LIMIT_SAME_PHYSICAL_FUTURE_R2
import TOD4_S1_ACTUAL_WIDENED_ARC_WINDOW_SAME_LIMIT_TWO_POINT_CLOCK
import TOD4_S1_ACTUAL_COMPACT_WIDENED_AUXILIARY_UNIT_CHART_SPEED_R2
import TOD4_S1_ACTUAL_RETURNING_NATIVE_CHART_AE_DERIVATIVE

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

set_option maxHeartbeats 950000 in
/-- In a fixed actual original chart, shrinking widened curves with
their own unit auxiliary velocities give both the exact original
future causal a.e. derivative and a nonzero limiting clock chord.
All speed thresholds are fixed before any approximating curve. -/
theorem ClassificationInput.actualS1_actual_native_widening_unit_arcs_supply_both_original_limit_controls
    (H : ClassificationInput (M:=M) (S:=S)) (V : (p : M)→TVec p) (p : M)
    {O : Set SpaceTimeModel} (Oopen : IsOpen O) (ho : O⊆(extChartAt STModel p).target)
    (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (CV : ChartCone (coordTensor H.g p) O (writtenTime V p))
    (FV : ∀ x∈O,FutureTimelike H.g H.timeDirection ((extChartAt STModel p).symm x)
       (V ((extChartAt STModel p).symm x)))
    (K : Set SpaceTimeModel) (Kc : IsCompact K) (KO : K⊆O)
    (AC : ContinuousOn (H.originalAuxiliaryNullMetric V p) K)
    (AP : ∀ x∈K,∀ w : SpaceTimeModel,w≠0→0<H.originalAuxiliaryNullMetric V p x w w)
    (z : SpaceTimeModel) (Z : z∈O) :
    ∃ (ell : SpaceTimeModel→L[ℝ]ℝ) (ε m : ℝ),0<ε ∧ 0<m ∧
      ∀ (γ : ℕ→ℝ→SpaceTimeModel) (b : ℝ→SpaceTimeModel) (a d : ℝ)
        (β : ℕ→ℝ),Tendsto β atTop (𝓝 0) →
      (∀ s∈Ioo a d,b s∈ball z (ε/2)) →
      (∀ r>0,∀ᶠ n in atTop,∀ s∈Ioo a d,dist (γ n s) (b s)<r) →
      (∀ᶠ n in atTop,∃ L : NNReal,LipschitzOnWith L (γ n) (Ioo a d)) →
      (∃ L : NNReal,LipschitzOnWith L b (Ioo a d)) →
      (∀ᶠ n in atTop,0≤β n ∧ ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
        γ n s∈K ∧ DifferentiableAt ℝ (γ n) s ∧
        H.originalAuxiliaryNullMetric V p (γ n s) (deriv (γ n) s) (deriv (γ n) s)=1 ∧
        Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (γ n s)) (writtenTime V p (γ n s)) (β n)
          (deriv (γ n) s) (deriv (γ n) s)≤0 ∧
        Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (γ n s)) (writtenTime V p (γ n s)) (β n)
          (deriv (γ n) s) (writtenTime V p (γ n s))≤0) →
      (∀ s∈Ioo a d,DifferentiableAt ℝ b s→
        ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) (b s) (deriv b s)) ∧
      ∀ s∈Ioo a d,∀ t∈Ioo a d,s≤t→m*(t-s)≤ell (b t-b s) := by
  let G := coordTensor H.g p
  let w := writtenTime V p
  let ell := -chartB G z (w z)
  have GC : ContinuousOn (chartB G) O := (actualChartB_smooth H.g H.g_smooth p).continuousOn.mono ho
  have Lpos (v : SpaceTimeModel) (U : ChartCausal G w z v) : 0<ell v := by
    change 0< -(chartB G z (w z) v)
    rw [chartB_symm H.g H.lorentz p z (w z) v]
    exact neg_pos.mpr U.2
  obtain ⟨ε,ε0,price⟩ := Tod4.actualS1_original_strict_conormal_uniform_on_wider_unit_cones
    G w O Oopen z Z CV GC (fun _=>ell) continuousOn_const Lpos
  obtain ⟨_,_,D,D0,cmp⟩ := Tod4.actualS1_auxiliary_positive_chart_compact_two_sided_speed
    (H.originalAuxiliaryNullMetric V p) K Kc AC AP
  let c := (Real.sqrt D)⁻¹
  have c0 : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr D0)
  refine ⟨ell,ε,ε*c,ε0,mul_pos ε0 c0,fun γ b a d β β0 cap uniform L Lb jet=>?_⟩
  have hb (s : ℝ) (S : s∈Ioo a d) : b s∈O :=
    (price (b s) (ball_subset_ball (half_lt_self ε0).le (cap s S))).1
  have UV : Tendsto (fun n=>β n*D) atTop (𝓝 0) := by
    simpa only [zero_mul] using β0.mul_const D
  have J : ∀ᶠ n in atTop,∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      DifferentiableAt ℝ (γ n) s ∧ c≤‖deriv (γ n) s‖ ∧
      chartB G (γ n s) (deriv (γ n) s) (deriv (γ n) s)≤(β n*D)*‖deriv (γ n) s‖^2 ∧
      chartB G (γ n s) (deriv (γ n) s) (w (γ n s))≤0 := by
    filter_upwards [jet] with n N
    filter_upwards [N.2] with s S t
    obtain ⟨X,Df,U,Q,F⟩ := S t
    refine ⟨Df,Tod4.actualS1_same_auxiliary_unit_velocity_pays_chart_widening_defect
      (chartB G (γ n s)) (chartB_symm H.g H.lorentz p (γ n s)) (w (γ n s)) (deriv (γ n) s)
      (CV.time (γ n s) (KO X)) (β n) D N.1 D0 U ((cmp _ X _).2) Q F⟩
  refine ⟨?_,?_⟩
  · obtain ⟨L₀,L₀b⟩ := Lb
    intro s T D
    exact H.actualS1_native_wider_observer_limit_has_original_time_orientation V p
      Oopen ho C CV GC γ b a d s c T c0 (hb s T)
      ((L₀b.continuousOn s T).continuousAt (isOpen_Ioo.mem_nhds T)) D (FV _ (hb s T)) _ UV uniform L J
  · exact Tod4.actualS1_same_widened_arc_window_retains_two_point_clock_price G w ell γ b a d c ε c0 ε0 z
      (fun x X=>(price x X).2) cap (fun n=>β n*D) UV uniform L J

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_native_widening_unit_arcs_supply_both_original_limit_controls
