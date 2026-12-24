import TOD4_TOD5_S1_ACTUAL_FIRST_RAW_TEMPORAL_THICKENING_RETAINS_THE_SAME_ORIGINAL_WIDENED_PATH_CAP_FOR_THE_WEAK_GRAPH
import TOD4_S1_ACTUAL_AUXILIARY_METRIC_NATIVE_CONNECTION_AND_RECHART_R2
import TOD4_S1_ACTUAL_COMPACT_WIDENED_AUXILIARY_UNIT_CHART_SPEED_R2

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 7500000 in
/-- The original first-width observer is future timelike on
every physical point of the copied label window. Its own
auxiliary metric supplies a uniform unit-speed price on a
real compact chart image and tests the same future cone as
the original time orientation. -/
theorem actualS1_the_same_original_width_observer_owns_the_compact_native_auxiliary_unit_price_and_original_future_sign
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (Q : Set M) (π : M→M)
    (width : ActualS1FirstThickeningPhysicalWidth H Q π V)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    (m : M) (K : Set SpaceTimeModel) (KC : IsCompact K)
    (read : ∀ z∈K,∃ x∈Q,π x∈(extChartAt STModel m).source∧z=extChartAt STModel m (π x)) :
    let g := coordTensor H.g m
    let A := H.actualS1AuxiliaryWrittenMetric V m
    let T := writtenTime V m
    let T₀ := writtenTime H.timeDirection m
    ∃ c>0,(∀ z∈K,∀ u : SpaceTimeModel,c*‖u‖^2≤chartB A z u u) ∧
      ∀ z∈K,∀ u : SpaceTimeModel,ChartCausal g T₀ z u→chartB g z u (T z)<0 := by
  intro g A T T₀
  let e := extChartAt STModel m
  let O : Set M := interior width.Z
  let U : Set SpaceTimeModel := e.target∩e.symm ⁻¹' O
  have UO : IsOpen U :=
    (continuousOn_extChartAt_symm m).isOpen_inter_preimage (isOpen_extChartAt_target m) isOpen_interior
  have KU : K⊆U := by
    intro z Z
    obtain ⟨x,X,Xe,rfl⟩ := read z Z
    refine ⟨e.map_source Xe,?_⟩
    change e.symm (e (π x))∈O
    rw [e.left_inv Xe]
    exact width.image X
  have VS' : ContDiffOn ℝ ∞ T U := fun z Z=>(VS m z Z.1).contDiffWithinAt
  have Vt (z : SpaceTimeModel) (Z : z∈U) :
      FutureTimelike H.g H.timeDirection (e.symm z) (V (e.symm z)) :=
    width.future _ (width.insideBZ (interior_subset Z.2))
  have Cone : ChartCone g U T := actual_chart_cone_with_local_observer
    H.g H.g_smooth H.lorentz V m inter_subset_left VS'.continuousOn (fun z Z=>(Vt z Z).1)
  have cone₀ : ChartCone g U T₀ := actualChartCone
    H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction m inter_subset_left
  have base : ContDiffOn ℝ ∞ (chartB g) U :=
    (actualChartB_smooth H.g H.g_smooth m).mono inter_subset_left
  have Ac : ContinuousOn (chartB A) K := by
    apply ContinuousOn.mono _ KU
    have A' : ContinuousOn (fun z=>horizon_auxiliary_observer_form (chartB g z) (T z)) U := by
      intro z Z
      exact (horizon_auxiliary_observer_form_smooth_at (chartB g) T z
        (base.contDiffAt (UO.mem_nhds Z)) (VS'.contDiffAt (UO.mem_nhds Z))
        (Cone.time z Z).ne).continuousAt.continuousWithinAt
    refine A'.congr ?_
    intro z _
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact actualS1_auxiliary_observer_metric_has_same_physical_pairings g T z u v
  have Ap (z : SpaceTimeModel) (Z : z∈K) (u : SpaceTimeModel) (nu : u≠0) :
      0<chartB A z u u := by
    rw [H.actualS1_auxiliary_written_metric_reads_same_original_form]
    exact horizon_auxiliary_observer_form_pos Cone (KU Z) u nu
  obtain ⟨c,c₀,_,_,bound⟩ := actualS1_auxiliary_positive_chart_compact_two_sided_speed (chartB A) K KC Ac Ap
  refine ⟨c,c₀,fun z Z u=>(bound z Z u).1,?_⟩
  intro z Z u hu
  have ZU := KU Z
  have Tt : ChartTimelike g T₀ z (T z) := by
    refine ⟨Cone.time z ZU,?_⟩
    change chartB (coordTensor H.g m) z (writtenTime V m z) (writtenTime H.timeDirection m z)<0
    rw [chartB_physical,writtenTime_read V m z ZU.1,writtenTime_read H.timeDirection m z ZU.1]
    exact (Vt z ZU).2
  exact cone₀.future_pair ZU hu Tt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_original_width_observer_owns_the_compact_native_auxiliary_unit_price_and_original_future_sign
