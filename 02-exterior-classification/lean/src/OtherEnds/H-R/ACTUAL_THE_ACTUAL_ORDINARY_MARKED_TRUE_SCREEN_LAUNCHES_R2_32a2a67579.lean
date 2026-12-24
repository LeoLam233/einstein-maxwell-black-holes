import TOD6_OTHER_END_ACTUAL_IN_ONE_ACTUAL_HORIZON_GRAPH_ROOM_ALL_NEARBY_INCOMING_MARKED_ORBITS_PAY_THE_FULL_RADIAL_STRIP_WITH_ORIGINAL_FLIGHT_VALUES_PARALLEL_VECTORS_AND_TRUE_CURVATURE_AT_EVERY_RADIUS_R2
import TOD6_OTHER_END_ACTUAL_THE_REAL_MARKED_ORBIT_IS_SMOOTH_TO_EVERY_ORDER_IN_ORIGINAL_TIME_IN_ALL_ITS_PHYSICAL_CHARTS_FROM_THE_ACTUAL_AUTONOMOUS_EQUATION_ITSELF_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_AUTONOMOUS_PHYSICAL_MARKED_FRAME_EQUATION_PAYS_THE_EXACT_RADICAL_INITIAL_VELOCITY_AND_BOTH_COVARIANT_SCREEN_DERIVATIVES_FOR_THE_FIRST_DISK
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.other_end_actual_true_marked_orbit_has_the_same_radial_launch_box_for_a_whole_interval_of_its_physical_time
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel)
    (lam:(q:M)→TVec q→L[ℝ]ℝ) (s:ℝ)
    (hH:∀ t:ℝ,γ t∈H.HplusClosed ∧ γ t∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hSlots:∀ t:ℝ,let q:=γ t
      H.g q (L q) (L q)=0 ∧ H.g q (L q) (H.timeDirection q)≠0 ∧ H.g q (L q) (E 0 t)=0 ∧ H.g q (L q) (E 1 t)=0)
    (hJ:∀ t:ℝ,∀ p:M,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    ∃ (V:Set M) (D:H.ActualHorizonGraphBox (γ s) V) (ε:ℝ),0<ε ∧ ∃ T∈𝓝 s,
      ∀ a:ℝ×ℝ,‖a‖<ε → ∀ t∈T,H.OwnsClosedPhysicalRadialStripAt (γ s) ((extChartAt STModel (γ s)) (γ s)) D.L
        (γ t) (a.1 • E 0 t+a.2 • E 1 t) (L (γ t)) := by
  let k:=fun t:ℝ => L (γ t)
  have hRead (t:ℝ):ContinuousAt (fun v:ℝ => chartForward (γ t) (γ v) (E 0 v)) t ∧
      ContinuousAt (fun v:ℝ => chartForward (γ t) (γ v) (E 1 v)) t:=by
    have hZ:=H.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart
      γ hγ L E lam (γ t) t (mem_extChartAt_source _) (fun y => hJ y (γ t))
    exact ⟨hZ.snd.fst.continuousAt,hZ.snd.snd.continuousAt⟩
  let c:=fun (t u:ℝ) => γ (t+u)
  have hc (t:ℝ):c t 0=γ t ∧ ContinuousAt (c t) 0 ∧ (∀ᶠ u:ℝ in 𝓝 0,c t u∈H.HplusClosed) ∧
      ∀ j:M,γ t∈(extChartAt STModel j).source →
        HasDerivAt (fun u:ℝ => (extChartAt STModel j) (c t u)) (chartForward j (γ t) (k t)) 0:=by
    refine ⟨congrArg γ (add_zero t),hγ.continuousAt.comp (f:=fun u:ℝ => t+u) (continuous_const.add continuous_id).continuousAt,
      Eventually.of_forall (fun u:ℝ => (hH (t+u)).1),?_⟩
    intro j hj
    have hV:=(H.other_end_actual_original_marked_frame_ode_pays_the_screen_jacobi_initial_clock_and_radical_data γ L E lam j t (hJ t j hj).1).1
    have hd:HasDerivAt (fun u:ℝ => t+u) 1 0:=(hasDerivAt_id (0:ℝ)).const_add t
    have hV':HasDerivAt (fun a:ℝ => (extChartAt STModel j) (γ a)) (chartForward j (γ t) (k t)) (t+0):=by simpa only [add_zero] using hV
    simpa only [one_smul,Function.comp_def,c] using hV'.scomp 0 hd
  exact H.other_end_actual_original_horizon_frame_owns_a_whole_open_product_of_true_radial_strips_with_native_speed_curvature γ hγ k (E 0) (E 1) hH hSlots hRead c hc s

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_true_marked_orbit_has_the_same_radial_launch_box_for_a_whole_interval_of_its_physical_time
