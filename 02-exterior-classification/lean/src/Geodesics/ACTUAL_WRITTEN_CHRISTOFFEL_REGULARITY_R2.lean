import GEODESIC_ACTUAL_WRITTEN_COEFFICIENT_JETS
import GEODESIC_ACTUAL_WRITTEN_METRIC_DETERMINANT
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

open scoped Manifold ContDiff BigOperators
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]

private theorem actualChristoffel_finsetSum (s : Set SpaceTimeModel) (T : Finset Ix4)
    (f : Ix4 → SpaceTimeModel → ℝ) (h : ∀ i ∈ T, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun x => ∑ i ∈ T, f i x) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c := (0 : ℝ)))
  | @insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem actualWrittenChristoffel_contDiffOn
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (p : M) (a i j : Ix4) :
    ContDiffOn ℝ ∞ (fun x => christoffel (coordTensor g p) x a i j)
      (extChartAt STModel p).target := by
  let U := (extChartAt STModel p).target
  let G := coordTensor g p
  have hInv (a b : Ix4) : ContDiffOn ℝ ∞ (fun x => ((G x)⁻¹) a b) U :=
    actualMatrix_inverse_coefficient_contDiffOn U G
      (actualWrittenMetric_coefficient_contDiffOn g hg p)
      (fun x hx => actualWrittenMetric_det_ne_zero g hL p x hx) a b
  have hD (i j k : Ix4) :
      ContDiffOn ℝ ∞ (fun x => chartPartial (fun y => G y i j) x k) U :=
    actualWrittenMetric_chartPartial_contDiffOn g hg p i j k
  have hs : ContDiffOn ℝ ∞ (fun x => ∑ b : Ix4, ((G x)⁻¹) a b *
      (chartPartial (fun y => G y b j) x i + chartPartial (fun y => G y b i) x j -
       chartPartial (fun y => G y i j) x b)) U := by
    apply actualChristoffel_finsetSum
    intro b _
    exact (hInv a b).mul (((hD b j i).add (hD b i j)).sub (hD i j b))
  exact hs.div contDiffOn_const (fun _ _ => by norm_num)

end EMClassification
#print axioms EMClassification.actualWrittenChristoffel_contDiffOn
