import TOD4_S1_ACTUAL_EVENTUALLY_NATIVE_WIDER_LIMIT_CAUSAL_R2
import TOD6_HORIZON_ACTUAL_LOCAL_OBSERVER_PHASE_METRIC_READ

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The auxiliary smooth observer is used for the wider approximants,
not to redefine their limiting physical time orientation. On the same
true Lorentz chart at a common future point it selects exactly the
original future cone. -/
theorem ClassificationInput.actualS1_original_and_smooth_observer_choose_same_physical_future
    (H : ClassificationInput (M:=M) (S:=S)) (V : (p : M)→TVec p) (p : M)
    {O : Set SpaceTimeModel} (ho : O⊆(extChartAt STModel p).target)
    (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (CV : ChartCone (coordTensor H.g p) O (writtenTime V p))
    {x u : SpaceTimeModel} (X : x∈O)
    (future : FutureTimelike H.g H.timeDirection ((extChartAt STModel p).symm x)
       (V ((extChartAt STModel p).symm x))) :
    ChartCausal (coordTensor H.g p) (writtenTime V p) x u ↔
      ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) x u := by
  let e := extChartAt STModel p
  let B := chartB (coordTensor H.g p) x
  let v := writtenTime V p x
  let o := writtenTime H.timeDirection p x
  have F : B v o<0 := by
    change chartB (coordTensor H.g p) x (writtenTime V p x) (writtenTime H.timeDirection p x)<0
    have eq := physicalPairing_inverse_chart H.g p x (ho X) (V (e.symm x)) (H.timeDirection (e.symm x))
    exact lt_of_eq_of_lt ((chartB_physical H.g p x _ _).trans eq) future.2
  have F' : B o v<0 := by
    change chartB (coordTensor H.g p) x o v<0
    rw [chartB_symm H.g H.lorentz p x o v]
    exact F
  constructor
  · intro U
    have T : ChartTimelike (coordTensor H.g p) (writtenTime V p) x o := ⟨C.time x X,F'⟩
    exact ⟨U.1,CV.future_pair X U T⟩
  · intro U
    have T : ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p) x v := ⟨CV.time x X,F⟩
    exact ⟨U.1,C.future_pair X U T⟩

/-- Shrinking widened curves normalized by the same smooth auxiliary
observer give the original physical future causal derivative on each
local limit window. No sign conversion is needed on the wider cones. -/
theorem ClassificationInput.actualS1_native_wider_observer_limit_has_original_time_orientation
    (H : ClassificationInput (M:=M) (S:=S)) (V : (p : M)→TVec p) (p : M)
    {O : Set SpaceTimeModel} (Oopen : IsOpen O) (ho : O⊆(extChartAt STModel p).target)
    (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (CV : ChartCone (coordTensor H.g p) O (writtenTime V p))
    (GC : ContinuousOn (chartB (coordTensor H.g p)) O)
    (γ : ℕ→ℝ→SpaceTimeModel) (b : ℝ→SpaceTimeModel) (a d t c : ℝ)
    (TI : t∈Ioo a d) (c0 : 0<c) (bO : b t∈O) (bc : ContinuousAt b t) (bD : DifferentiableAt ℝ b t)
    (F : FutureTimelike H.g H.timeDirection ((extChartAt STModel p).symm (b t))
      (V ((extChartAt STModel p).symm (b t))))
    (relax : ℕ→ℝ) (relax0 : Tendsto relax atTop (𝓝 0))
    (uniform : ∀ r>0,∀ᶠ n in atTop,∀ s∈Ioo a d,dist (γ n s) (b s)<r)
    (Lip : ∀ᶠ n in atTop,∃ K : NNReal,LipschitzOnWith K (γ n) (Ioo a d))
    (vel : ∀ᶠ n in atTop,∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      DifferentiableAt ℝ (γ n) s ∧ c≤‖deriv (γ n) s‖ ∧
      chartB (coordTensor H.g p) (γ n s) (deriv (γ n) s) (deriv (γ n) s)≤relax n*‖deriv (γ n) s‖^2 ∧
      chartB (coordTensor H.g p) (γ n s) (deriv (γ n) s) (writtenTime V p (γ n s))≤0) :
    ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) (b t) (deriv b t) := by
  apply (H.actualS1_original_and_smooth_observer_choose_same_physical_future V p ho C CV bO F).mp
  exact Tod4.actualS1_eventually_native_wider_arcs_give_original_chart_causal_velocity
    (coordTensor H.g p) (writtenTime V p) O Oopen CV GC γ b a d t c TI c0 bO bc bD relax relax0 uniform Lip vel

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_and_smooth_observer_choose_same_physical_future
#print axioms EMClassification.ClassificationInput.actualS1_native_wider_observer_limit_has_original_time_orientation
