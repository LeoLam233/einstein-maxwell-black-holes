import GEODESIC_ACTUAL_NORMAL_ENERGY
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! Local primitives for the original four-dimensional coordinate
contractions. The input is exactly the six curl slots, not an assumed
global primitive or a vanishing-period hypothesis. -/
namespace EMClassification.Tod4
open Set Filter
open scoped Manifold Topology BigOperators
noncomputable section

theorem oneDerivative_axis
    (A : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (x u v : SpaceTimeModel) (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y => A y v) x u = (fderiv ℝ A x u) v := by
  let L := ContinuousLinearMap.apply ℝ ℝ v
  exact congrArg (fun D : SpaceTimeModel →L[ℝ] ℝ => D u)
    (L.hasFDerivAt.comp x hA.hasFDerivAt).fderiv

theorem chart_oneDerivative_symm
    (A : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (x : SpaceTimeModel) (hA : DifferentiableAt ℝ A x)
    (hcurl : ∀ i j : Ix4,
      chartPartial (fun y => A y (eAxis j)) x i =
      chartPartial (fun y => A y (eAxis i)) x j)
    (u v : SpaceTimeModel) :
    fderiv ℝ A x u v = fderiv ℝ A x v u := by
  let C := fderiv ℝ A x
  have hc (i j : Ix4) : C (eAxis i) (eAxis j) = C (eAxis j) (eAxis i) := by
    have h := hcurl i j
    unfold chartPartial at h
    rwa [oneDerivative_axis A x (eAxis i) (eAxis j) hA,
      oneDerivative_axis A x (eAxis j) (eAxis i) hA] at h
  have hsum (w z : SpaceTimeModel) :
      C w z = ∑ i : Ix4, ∑ j : Ix4, w i * (z j * C (eAxis i) (eAxis j)) := by
    calc
      _ = C (∑ i, w i • eAxis i) (∑ j, z j • eAxis j) :=
        congrArg₂ (fun (q r : SpaceTimeModel) => C q r)
          (sum_smul_eAxis w).symm (sum_smul_eAxis z).symm
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  change C u v = C v u
  rw [hsum u v, hsum v u, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hc i j]
  ring

theorem trueChartPoincare
    (A : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (U : Set SpaceTimeModel) (hU : IsOpen U) (hconv : Convex ℝ U)
    (hA : DifferentiableOn ℝ A U)
    (hcurl : ∀ x ∈ U, ∀ i j : Ix4,
      chartPartial (fun y => A y (eAxis j)) x i =
      chartPartial (fun y => A y (eAxis i)) x j) :
    ∃ f, ∀ x ∈ U, HasFDerivAt f (A x) x :=
  hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU hA
    (fun x hx u v => chart_oneDerivative_symm A x
      ((hA x hx).differentiableAt (hU.mem_nhds hx)) (hcurl x hx) u v)

/-- At every true chart point the primitive is obtained on a real open
neighborhood by shrinking to a Euclidean ball contained in the chart. -/
theorem trueChartPoincare_near
    (A : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (U : Set SpaceTimeModel) (hU : IsOpen U)
    (hA : DifferentiableOn ℝ A U)
    (hcurl : ∀ x ∈ U, ∀ i j : Ix4,
      chartPartial (fun y => A y (eAxis j)) x i =
      chartPartial (fun y => A y (eAxis i)) x j)
    (x : SpaceTimeModel) (hx : x ∈ U) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧
      ∃ f, ∀ z ∈ Metric.ball x r, HasFDerivAt f (A z) z := by
  obtain ⟨r,hr,hbase⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨r,hr,hbase,trueChartPoincare A _ Metric.isOpen_ball (convex_ball _ _)
    (hA.mono hbase) (fun z hz => hcurl z (hbase hz))⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.oneDerivative_axis
#print axioms EMClassification.Tod4.chart_oneDerivative_symm
#print axioms EMClassification.Tod4.trueChartPoincare
#print axioms EMClassification.Tod4.trueChartPoincare_near
