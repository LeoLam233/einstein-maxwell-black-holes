import STATIONARY_WRITTEN_CHART_CORE_R3
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

open Set
open scoped Manifold
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- At every point of the actual chart target, not merely its center,
the inverse chart derivative is bijective on the original physical
tangent space. These are the actual two atlas derivative identities. -/
theorem actualWrittenInverseDerivative_bijective
    (p : M) (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target) :
    let e := extChartAt STModel p
    Function.Bijective (mfderiv STModel STModel e.symm z :
      SpaceTimeModel →L[ℝ] TVec (e.symm z)) := by
  let e := extChartAt STModel p
  let J : SpaceTimeModel →L[ℝ] TVec (e.symm z) :=
    mfderiv STModel STModel e.symm z
  let K : TVec (e.symm z) →L[ℝ] SpaceTimeModel :=
    mfderiv STModel STModel e (e.symm z)
  have hleft (w : SpaceTimeModel) : K (J w) = w := by
    have ht := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := STModel) (x := p) hz
    rw [show Set.range STModel = Set.univ from by simp [STModel],mfderivWithin_univ] at ht
    exact congrArg (fun L : SpaceTimeModel →L[ℝ] SpaceTimeModel => L w) ht
  have hright (v : TVec (e.symm z)) : J (K v) = v :=
    physicalTangent_chart_right_inverse p z hz v
  exact ⟨Function.LeftInverse.injective hleft,Function.RightInverse.surjective hright⟩

end EMClassification

#print axioms EMClassification.actualWrittenInverseDerivative_bijective
