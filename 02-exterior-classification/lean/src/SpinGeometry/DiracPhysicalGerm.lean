import C30RSeatSpin.ActualGrowingSpinor
import integration_tod3.SpinActualTheTrueDistinguishedGrowingSpinorAndItsWeightedDiracErrorAreConstructedFromTheOriginalEndMetricJet

/-! Actual log clock, true exterior cutoff and equality of the complete
conformal metric jets for physical germs. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
variable {Y I:Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y] [Fintype I]

theorem true_marked_log_clock_and_escape (D:ActualSpinEndHeightCover Y I)
    (A:ActualSpatialMetricAtlas Y) (i:I) (p:Y) (b:ℝ)
    (reg:∀x∈D.tail i,b<D.depth i x→‖A.chart p x‖=Real.exp (D.depth i x)) :
    Tendsto (fun x=>‖A.chart p x‖) (D.markedEndFilter i) atTop ∧
      ∀ᶠx in D.markedEndFilter i,D.height x=Real.log ‖A.chart p x‖ := by
  have deep (v:ℝ): ∀ᶠx in D.markedEndFilter i,x∈D.tail i ∧ v<D.depth i x :=
    (D.eventually_on_same_marked_end i _).2 ⟨v+1,fun x hx hh=>⟨hx,(lt_add_one _).trans_le hh⟩⟩
  constructor
  · apply tendsto_atTop.mpr
    intro z
    filter_upwards [deep (max z b)] with x hx
    have low: z<D.depth i x:=(le_max_left _ _).trans_lt hx.2
    rw [reg x hx.1 ((le_max_right _ _).trans_lt hx.2)]
    linarith only [low,Real.add_one_le_exp (D.depth i x)]
  · filter_upwards [deep (max 2 b)] with x hx
    rw [reg x hx.1 ((le_max_right _ _).trans_lt hx.2),Real.log_exp,D.height_on_end i hx.1,
      actual_spin_depth_profile_far _ ((le_max_left _ _).trans hx.2.le)]

theorem physical_conformal_first_jet_respects_the_true_lapse_germ (h:SpatialCov2)
    {L G:SpaceModel→ℝ} {x:SpaceModel} (g:L=ᶠ[𝓝 x] G) :
    nativeSpinConformalMetric h L x=nativeSpinConformalMetric h G x ∧
      actualNativeMetricAxisJetCost (nativeSpinConformalMetric h L) x=
        actualNativeMetricAxisJetCost (nativeSpinConformalMetric h G) x := by
  have eq:(fun y i j=>nativeSpinConformalMetric h L y i j)=ᶠ[𝓝 x]
      (fun y i j=>nativeSpinConformalMetric h G y i j):=by
    filter_upwards [g] with y e
    simp only [nativeSpinConformalMetric,e]
  refine ⟨eq.eq_of_nhds,?_⟩
  unfold actualNativeMetricAxisJetCost
  rw [eq.fderiv_eq]
#print axioms true_marked_log_clock_and_escape
#print axioms physical_conformal_first_jet_respects_the_true_lapse_germ
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin