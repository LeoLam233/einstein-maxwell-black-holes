import TOD4_S1_ACTUAL_WIDENING_UNIT_ARCS_LOCAL_SAME_LIMIT_BOTH_CONTROLS

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1000000 in
/-- Shrinking wider approximating arcs obey the native cone and the
actual positive clock already chosen before the finite observation
cutoffs. In particular there is no second choice of cutoff radius
after the argument returns to the original physical chart. -/
theorem ClassificationInput.actualS1_same_widened_arcs_obey_preselected_original_clock
    (H : ClassificationInput (M:=M) (S:=S)) (V : (p : M)→TVec p) (p : M)
    (O : Set SpaceTimeModel) (Oopen : IsOpen O) (ho : O⊆(extChartAt STModel p).target)
    (K : Set SpaceTimeModel) (KO : K⊆O)
    (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (CV : ChartCone (coordTensor H.g p) O (writtenTime V p))
    (FV : ∀ x∈O,FutureTimelike H.g H.timeDirection ((extChartAt STModel p).symm x)
       (V ((extChartAt STModel p).symm x)))
    (z : SpaceTimeModel) (ell : SpaceTimeModel→L[ℝ]ℝ) (ε D : ℝ) (ε0 : 0<ε) (D0 : 0<D)
    (Q : ∀ x∈K,∀ u : SpaceTimeModel,H.originalAuxiliaryNullMetric V p x u u≤D*‖u‖^2)
    (L0 : ∀ y∈ball z ε,∀ u,‖u‖=1→chartB (coordTensor H.g p) y u u≤ε →
        chartB (coordTensor H.g p) y u (writtenTime V p y)≤0→ε<ell u)
    (γ : ℕ→ℝ→SpaceTimeModel) (b : ℝ→SpaceTimeModel) (a d : ℝ)
    (β : ℕ→ℝ) (β0 : Tendsto β atTop (𝓝 0))
    (Kb : ∀ s∈Ioo a d,b s∈K∩ball z (ε/2))
    (uniform : ∀ r>0,∀ᶠ n in atTop,∀ s∈Ioo a d,dist (γ n s) (b s)<r)
    (L : ∀ᶠ n in atTop,∃ A : NNReal,LipschitzOnWith A (γ n) (Ioo a d))
    (Lb : ∃ A : NNReal,LipschitzOnWith A b (Ioo a d))
    (jet : ∀ᶠ n in atTop,0≤β n ∧ ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      γ n s∈K ∧ DifferentiableAt ℝ (γ n) s ∧
      H.originalAuxiliaryNullMetric V p (γ n s) (deriv (γ n) s) (deriv (γ n) s)=1 ∧
      Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (γ n s)) (writtenTime V p (γ n s)) (β n)
        (deriv (γ n) s) (deriv (γ n) s)≤0 ∧
      Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (γ n s)) (writtenTime V p (γ n s)) (β n)
        (deriv (γ n) s) (writtenTime V p (γ n s))≤0) :
    (∀ s∈Ioo a d,DifferentiableAt ℝ b s→
      ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) (b s) (deriv b s)) ∧
    ∀ s∈Ioo a d,∀ t∈Ioo a d,s≤t→(ε*(Real.sqrt D)⁻¹)*(t-s)≤ell (b t-b s) := by
  let G := coordTensor H.g p
  let w := writtenTime V p
  let c := (Real.sqrt D)⁻¹
  have GC : ContinuousOn (chartB G) O := (actualChartB_smooth H.g H.g_smooth p).continuousOn.mono ho
  have c0 : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr D0)
  have UV : Tendsto (fun n=>β n*D) atTop (𝓝 0) := by
    simpa only [zero_mul] using β0.mul_const D
  have J : ∀ᶠ n in atTop,∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      DifferentiableAt ℝ (γ n) s ∧ c≤‖deriv (γ n) s‖ ∧
      chartB G (γ n s) (deriv (γ n) s) (deriv (γ n) s)≤(β n*D)*‖deriv (γ n) s‖^2 ∧
      chartB G (γ n s) (deriv (γ n) s) (w (γ n s))≤0 := by
    filter_upwards [jet] with n N
    filter_upwards [N.2] with s S t
    obtain ⟨X,Df,U,B,F⟩ := S t
    exact ⟨Df,Tod4.actualS1_same_auxiliary_unit_velocity_pays_chart_widening_defect
      (chartB G (γ n s)) (chartB_symm H.g H.lorentz p (γ n s)) (w (γ n s)) (deriv (γ n) s)
      (CV.time (γ n s) (KO X)) (β n) D N.1 D0 U (Q _ X _) B F⟩
  refine ⟨?_,?_⟩
  · obtain ⟨A,AA⟩ := Lb
    intro s S f
    have B : b s∈O := KO (Kb s S).1
    exact H.actualS1_native_wider_observer_limit_has_original_time_orientation V p
      Oopen ho C CV GC γ b a d s c S c0 B
      ((AA.continuousOn s S).continuousAt (isOpen_Ioo.mem_nhds S)) f (FV _ B) _ UV uniform L J
  · exact Tod4.actualS1_same_widened_arc_window_retains_two_point_clock_price G w ell γ b a d c ε c0 ε0 z
      L0 (fun x X=>(Kb x X).2) (fun n=>β n*D) UV uniform L J

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_widened_arcs_obey_preselected_original_clock

