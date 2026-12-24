import TOD4_S1_ACTUAL_SAME_PHYSICAL_BOUNDED_LSC_VALUE_LOCAL_NORMALIZED_SMOOTHER_R3
import TOD4_S1_ACTUAL_NATIVE_AUXILIARY_EXP_RADIAL_AVERAGE_SINGLE_SCALAR_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Equality on arbitrary physical overlaps of the finite cover,
including the normalizing integral. The second IVP is automatic at
exactly the active vectors of the first. No compatibility of
coordinate radii, chart averages, or cutoffs is an input. -/
theorem ClassificationInput.actualS1_two_true_native_rooms_give_identical_normalized_mean
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (p q : M) (A : ActualS1AuxiliaryBorelRoom H V O p) (B : ActualS1AuxiliaryBorelRoom H V O q)
    (x : M) (X : x∈A.ambient) (Y : x∈B.ambient) (ψ : ℝ→ℝ)
    (a : ∀ z∈A.K,∀ u : SpaceTimeModel,actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V p) ψ (z,u)≠0→(z,u)∈A.A.domain)
    (b : ∀ z∈B.K,∀ u : SpaceTimeModel,actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V q) ψ (z,u)≠0→(z,u)∈B.A.domain)
    (h : M→ℝ) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    B.average ψ h (f x)/B.mass ψ (f x)=A.average ψ h (e x)/A.mass ψ (e x) := by
  intro e f
  let G := H.actualS1AuxiliaryWrittenMetric V p
  let F := H.actualS1AuxiliaryWrittenMetric V q
  let J := H.actualS1NativeChartTangentEquiv X.1 Y.1
  have pair (u v : SpaceTimeModel) : chartB F (f x) (J u) (J v)=chartB G (e x) u v := by
    have E := (H.actualS1_auxiliary_observer_metric_has_true_written_overlap_isometry V p q x X.1 Y.1).pair u v
    change chartB F (H.rechart p q (e x)) (J u) (J v)=chartB G (e x) u v at E
    rwa [show H.rechart p q (e x)=f x from H.rechart_val X.1 q] at E
  have room (u : SpaceTimeModel) (U : actualS1MetricRadialDensity G ψ (e x,u)≠0) :
      (e x,u)∈A.A.domain ∧ (f x,J u)∈B.A.domain := by
    refine ⟨a _ (A.UK X.2) _ U,b _ (B.UK Y.2) _ (fun Z=>U ?_)⟩
    have E := actualS1_cross_native_radial_density_covariant_under_transport G F (e x) (f x)
      J.toContinuousLinearMap pair ψ u
    change |J.toContinuousLinearMap.det| * actualS1MetricRadialDensity F ψ (f x,J u)=_ at E
    rw [Z,mul_zero] at E
    exact E.symm
  have same (g : M→ℝ) : B.average ψ g (f x)=A.average ψ g (e x) :=
    H.actualS1_auxiliary_exp_averages_are_one_original_scalar V O Oo KT VS p q x X.1 Y.1
      A.A B.A Subset.rfl Subset.rfl ψ room g
  have mass := same (fun _=>1)
  simp only [ActualS1AuxiliaryBorelRoom.average,mul_one] at mass
  exact congrArg₂ (fun a b : ℝ=>a/b) (same h) mass

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_two_true_native_rooms_give_identical_normalized_mean
