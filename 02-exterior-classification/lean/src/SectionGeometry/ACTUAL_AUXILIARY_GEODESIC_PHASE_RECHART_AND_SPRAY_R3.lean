import TOD4_S1_ACTUAL_AUXILIARY_METRIC_NATIVE_CONNECTION_AND_RECHART_R2
import RAY_ACTUAL_FLIGHT_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open EMClassification.Tod3.StationaryRicci GeodesicPath ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.actualS1_positive_auxiliary_written_spray_is_regular
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y) (p : M) :
    let e := extChartAt STModel p
    RegularSpray (H.actualS1AuxiliaryWrittenMetric V p) (e.target∩e.symm ⁻¹' O) := by
  intro e
  let U := e.target∩e.symm ⁻¹' O
  let G := H.actualS1AuxiliaryWrittenMetric V p
  let P := (Prod.fst : GeodesicState→SpaceTimeModel) ⁻¹' U
  obtain ⟨Uo,GS,Reg,_,_⟩ := H.actualS1_auxiliary_written_metric_has_native_regular_connection V p O Oo KT VS
  have SP : ContDiffOn ℝ ∞ (geodesicField G) P := by
    have f : geodesicField G=(fun z : GeodesicState=>(z.2,-chartGamma G z.1 z.2 z.2)) := by
      funext z
      exact Prod.ext rfl (chartGamma_geodesic G z.1 z.2)
    rw [f]
    have Γ := (actual_chartGammaCLM_smooth G U Uo GS (fun x X=>(Reg x X).2.1)).comp
      (contDiff_fst (𝕜:=ℝ) (E:=SpaceTimeModel) (F:=SpaceTimeModel)).contDiffOn (fun _ (h : _∈P)=>h)
    exact contDiff_snd.contDiffOn.prodMk
      (((Γ.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn).neg)
  exact fun x X=>((SP.contDiffAt ((Uo.preimage continuous_fst).mem_nhds X))).of_le (by simp)

/-- Genuine auxiliary geodesic motion in every receiving native chart.
The trajectory is in the physical open tube where the auxiliary
observer is timelike. -/
structure ActualS1AuxiliaryGeoAt
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (O : Set M)
    (c : ℝ→M×SpaceTimeModel) (t : ℝ) : Prop where
  cont : ContinuousAt (Prod.fst∘c) t
  within : (c t).1∈O
  read : ∀ p : M,(c t).1∈(extChartAt STModel p).source→
    HasDerivAt (phaseIn p∘c) (geodesicField (H.actualS1AuxiliaryWrittenMetric V p) (phaseIn p (c t))) t

theorem ClassificationInput.actualS1_auxiliary_geodesic_in_one_chart_has_all_real_chart_jets
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (c : ℝ→M×SpaceTimeModel) (t : ℝ) (p : M) (C : ContinuousAt (Prod.fst∘c) t) (O₀ : (c t).1∈O)
    (P : (c t).1∈(extChartAt STModel p).source)
    (D : HasDerivAt (phaseIn p∘c) (geodesicField (H.actualS1AuxiliaryWrittenMetric V p) (phaseIn p (c t))) t) :
    ActualS1AuxiliaryGeoAt H V O c t := by
  refine ⟨C,O₀,fun q Q=>?_⟩
  let φ := H.rechart p q
  let u := phaseIn p (c t)
  have he : stateMap φ u=phaseIn q (c t) := H.rechart_state P Q
  have P2 : ContDiffAt ℝ (1+1) φ u.1 := (H.rechart_iso P Q).smooth
  have Γ := H.actualS1_same_positive_auxiliary_connection_under_true_rechart V O Oo KT VS p q (c t).1 O₀ P Q
  rw [←he,←Γ.spray (z:=u)]
  apply (stateMap_jet P2 D rfl).congr_of_eventuallyEq
  filter_upwards [C.eventually ((isOpen_extChartAt_source p).eventually_mem P),
    C.eventually ((isOpen_extChartAt_source q).eventually_mem Q)] with s A B
  exact (H.rechart_state (z:=c s) A B).symm

theorem ClassificationInput.actualS1_auxiliary_native_written_geodesic_produces_same_physical_jet
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (c : ℝ→GeodesicState) (t : ℝ) (p : M)
    (P : (c t).1∈(extChartAt STModel p).target) (O₀ : ((extChartAt STModel p).symm (c t).1)∈O)
    (D : HasDerivAt c (geodesicField (H.actualS1AuxiliaryWrittenMetric V p) (c t)) t) :
    ActualS1AuxiliaryGeoAt H V O (phaseOut p∘c) t := by
  apply H.actualS1_auxiliary_geodesic_in_one_chart_has_all_real_chart_jets V O Oo KT VS
    (phaseOut p∘c) t p ?_ O₀ ((extChartAt STModel p).map_target P) ?_
  · exact ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds P)).comp
      (f:=Prod.fst∘c) D.continuousAt.fst
  · rw [comp_apply,phaseIn_out _ P]
    apply D.congr_of_eventuallyEq
    filter_upwards [D.continuousAt.fst.eventually ((isOpen_extChartAt_target p).eventually_mem P)] with s S
    exact phaseIn_out p S

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_positive_auxiliary_written_spray_is_regular
#print axioms EMClassification.ClassificationInput.actualS1_auxiliary_geodesic_in_one_chart_has_all_real_chart_jets
#print axioms EMClassification.ClassificationInput.actualS1_auxiliary_native_written_geodesic_produces_same_physical_jet
