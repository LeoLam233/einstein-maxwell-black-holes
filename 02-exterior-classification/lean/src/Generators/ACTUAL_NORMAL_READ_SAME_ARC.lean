import GEODESIC_ACTUAL_NORMAL_WORLD_R4
import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The common normal box recovers the actual endpoint tangent of
a known short ambient affine arc. In particular the normal-world
nullity and the orientation do not come from a second geodesic. -/
theorem ActualNormalBox.reads_same_short_original_arc
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    {A : ActualChartIVP G O z} (B : ActualNormalBox A)
    (hS : RegularSpray G O) (q : ℝ → GeodesicState)
    (hq : TrueGeodesicArc G O q (Icc (0:ℝ) 1))
    (hx : (q 0).1 ∈ ball z B.r)
    (hSmall : ‖(q 0).2‖ < B.δ) :
    B.log (q 0).1 (q 1).1 = (q 0).2 ∧
      B.tip (q 0).1 (q 1).1 = (q 1).2 := by
  have hd : q 0 ∈ A.domain := (B.src (q 0).1 hx (q 0).2 hSmall).2
  let Q := A.unitArc (q 0)
  have hQ : TrueGeodesicArc G O Q (Icc (0:ℝ) 1) := by
    intro t ht
    exact A.unitArc_true hd t ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2⟩
  have h0 : Q 0 = q 0 := A.unitArc_zero _
  have h1 : Q 1 = q 1 :=
    trueGeodesicArc_unique hS hQ hq h0 (right_mem_Icc.mpr (by norm_num))
  have he : A.exp ((q 0).1,(q 0).2) = (q 1).1 :=
    (A.unitArc_one hd).symm.trans (congrArg Prod.fst h1)
  have ht := (B.velocity_unique hx hSmall he).symm
  refine ⟨ht,?_⟩
  change (A.unitArc ((q 0).1,B.log (q 0).1 (q 1).1) 1).2 = (q 1).2
  rw [ht]
  exact congrArg Prod.snd h1

end
end EMClassification
#print axioms EMClassification.ActualNormalBox.reads_same_short_original_arc
