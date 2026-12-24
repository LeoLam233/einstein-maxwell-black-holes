import RAY_ACTUAL_REVERSE_TIME_R2
import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2

open Set
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
namespace ActualChartIVP

variable {G : Cov2} {O : Set SpaceTimeModel} {z x : SpaceTimeModel}
  (A : ActualChartIVP G O z)

theorem exp_zero_velocity (hG : RegularSpray G O) (hx : (x,0) ∈ A.domain) :
    A.exp (x,0) = x := by
  have hArc : TrueGeodesicArc G O (A.unitArc (x,0)) (Icc (0:ℝ) 1) :=
    fun t ht => A.unitArc_true hx t ⟨(by linarith only [ht.1]),ht.2⟩
  have hxO : x ∈ O := by
    have hz := (hArc 0 (by simp)).1
    rwa [A.unitArc_zero] at hz
  have hRest : TrueGeodesicArc G O (fun _ => (x,0)) (Icc (0:ℝ) 1) := by
    intro t ht
    refine ⟨hxO,?_⟩
    rw [geodesicField_zero]
    exact hasDerivAt_const t (x,0)
  have he := trueGeodesicArc_unique hG hArc hRest (A.unitArc_zero (x,0))
    (show (1:ℝ) ∈ Icc 0 1 by simp)
  exact (A.unitArc_one hx).symm.trans (congrArg Prod.fst he)

end ActualChartIVP
end
end EMClassification

#print axioms EMClassification.ActualChartIVP.exp_zero_velocity
