import TOD4_S1_ACTUAL_SAME_AUXILIARY_EXP_UNDER_NATIVE_OVERLAP_R3
import TOD4_S1_ACTUAL_AUXILIARY_RADIAL_VOLUME_TRUE_CHART_TRANSITION

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- At an actual point of a chart overlap the differential of the
native coordinate change is itself a linear equivalence. -/
def ClassificationInput.actualS1NativeChartTangentEquiv
    (H : ClassificationInput (M:=M) (S:=S)) {p q x : M}
    (P : x∈(extChartAt STModel p).source) (Q : x∈(extChartAt STModel q).source) :
    SpaceTimeModel≃L[ℝ]SpaceTimeModel := by
  let J := fderiv ℝ (H.rechart p q) (extChartAt STModel p x)
  have Jsur : Surjective J := fun w=>⟨chartForward p x (chartBackward q x w),
    (H.rechart_deriv P Q (chartBackward q x w)).trans (chartForward_backward q x Q w)⟩
  exact (LinearEquiv.ofBijective J.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=J.toLinearMap) rfl).mpr Jsur,Jsur⟩).toContinuousLinearEquiv

theorem ClassificationInput.actualS1_rechart_receives_same_averaging_vector
    (H : ClassificationInput (M:=M) (S:=S)) {p q x : M}
    (P : x∈(extChartAt STModel p).source) (Q : x∈(extChartAt STModel q).source) (u : SpaceTimeModel) :
    phaseOut p (extChartAt STModel p x,u)=
      phaseOut q (extChartAt STModel q x,H.actualS1NativeChartTangentEquiv P Q u) := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let v : GeodesicState := (e x,u)
  have E : (phaseOut p v).1=x := e.left_inv P
  have L := H.rechart_phase_val p q (v:=v) (e.map_source P) (E.symm ▸ Q)
  have T : stateMap (H.rechart p q) v=(f x,H.actualS1NativeChartTangentEquiv P Q u) :=
    Prod.ext (H.rechart_val P q) rfl
  rw [←T,L]
  exact (phaseOut_in q (E.symm ▸ Q)).symm

/-- The changed variables are the actual coordinate representatives of
one physical tangent vector. The integrand may be any function of the
physical endpoint. Only nonzero-density vectors need be in both IVPs. -/
theorem ClassificationInput.actualS1_auxiliary_exp_averages_are_one_original_scalar
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    (p q x : M) (P : x∈(extChartAt STModel p).source) (Q : x∈(extChartAt STModel q).source)
    {Op Oq : Set SpaceTimeModel} {zp zq : SpaceTimeModel}
    (A : ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V p) Op zp)
    (B : ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V q) Oq zq)
    (AP : Op⊆(extChartAt STModel p).target∩(extChartAt STModel p).symm ⁻¹' O)
    (BQ : Oq⊆(extChartAt STModel q).target∩(extChartAt STModel q).symm ⁻¹' O)
    (ψ : ℝ→ℝ)
    (rooms : ∀ u : SpaceTimeModel,actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V p) ψ
        (extChartAt STModel p x,u)≠0 →
      (extChartAt STModel p x,u)∈A.domain ∧
        (extChartAt STModel q x,H.actualS1NativeChartTangentEquiv P Q u)∈B.domain)
    (h : M→ℝ) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    let G := H.actualS1AuxiliaryWrittenMetric V p
    let F := H.actualS1AuxiliaryWrittenMetric V q
    (∫ w,actualS1MetricRadialDensity F ψ (f x,w)*h (f.symm (B.exp (f x,w)))) =
      ∫ u,actualS1MetricRadialDensity G ψ (e x,u)*h (e.symm (A.exp (e x,u))) := by
  intro e f G F
  let J := H.actualS1NativeChartTangentEquiv P Q
  have pair (u v : SpaceTimeModel) : chartB F (f x) (J u) (J v)=chartB G (e x) u v := by
    have E := (H.actualS1_auxiliary_observer_metric_has_true_written_overlap_isometry V p q x P Q).pair u v
    change chartB F (H.rechart p q (e x)) (J u) (J v)=chartB G (e x) u v at E
    rwa [show H.rechart p q (e x)=f x from H.rechart_val P q] at E
  rw [actualS1_cross_native_radial_integral_preserved_by_transport G F (e x) (f x) J pair ψ
    (fun w=>h (f.symm (B.exp (f x,w))))]
  apply integral_congr_ae
  filter_upwards with u
  by_cases n : actualS1MetricRadialDensity G ψ (e x,u)=0
  · rw [n,zero_mul,zero_mul]
  · obtain ⟨UA,UB⟩ := rooms u n
    have E := H.actualS1_auxiliary_written_exp_is_same_original_map_on_overlaps V O Oo KT VS p q
      A B AP BQ UA UB (H.actualS1_rechart_receives_same_averaging_vector P Q u)
    rw [show f.symm (B.exp (f x,J u))=e.symm (A.exp (e x,u)) from E.symm]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_rechart_receives_same_averaging_vector
#print axioms EMClassification.ClassificationInput.actualS1_auxiliary_exp_averages_are_one_original_scalar
