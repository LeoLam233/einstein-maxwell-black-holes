import EINSTEIN_MAXWELL
import Mathlib.Tactic.Ring

namespace EMClassification
open scoped BigOperators
noncomputable section

abbrev GeodesicState := SpaceTimeModel × SpaceTimeModel

/-- First-order geodesic flow in the actual chart. The lower/upper
    coordinates are position and tangent velocity respectively. -/
def geodesicField (g : Cov2) (z : GeodesicState) : GeodesicState :=
  (z.2, WithLp.toLp 2 (fun a : Ix4 =>
    -(∑ i, ∑ j, christoffel g z.1 a i j * z.2 i * z.2 j)))

def TrueGeodesicArc (g : Cov2) (O : Set SpaceTimeModel)
    (z : ℝ → GeodesicState) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (z t).1 ∈ O ∧ HasDerivAt z (geodesicField g (z t)) t

/-- The constant curve gives the exact fixed point along the actual
    zero section, needed for the exponential coordinate derivative. -/
theorem geodesicField_zero (g : Cov2) (p : SpaceTimeModel) :
    geodesicField g (p,0) = 0 := by
  apply Prod.ext
  · rfl
  · ext a
    simp [geodesicField]

theorem constant_geodesic (g : Cov2) {O : Set SpaceTimeModel}
    {p : SpaceTimeModel} (hp : p ∈ O) (I : Set ℝ) :
    TrueGeodesicArc g O (fun _ => (p,0)) I := by
  intro t ht
  refine ⟨hp, ?_⟩
  rw [geodesicField_zero]
  exact hasDerivAt_const t (p,0)

/-- Homogeneity of the actual radial velocity (no assumption on
    the chart being flat). -/
theorem geodesicField_rescale_second (g : Cov2) (p v : SpaceTimeModel) (σ : ℝ) :
    (geodesicField g (p,σ • v)).2 = (σ^2) • (geodesicField g (p,v)).2 := by
  ext a
  change (-(∑ i, ∑ j, christoffel g p a i j * (σ * v i) * (σ * v j))) =
    σ ^ 2 * (-(∑ i, ∑ j, christoffel g p a i j * v i * v j))
  rw [mul_neg]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end EMClassification

#print axioms EMClassification.geodesicField_zero
#print axioms EMClassification.constant_geodesic
#print axioms EMClassification.geodesicField_rescale_second
