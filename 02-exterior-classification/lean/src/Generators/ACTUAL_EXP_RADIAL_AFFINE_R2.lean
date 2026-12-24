import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2
import GEODESIC_ACTUAL_JOINT_EXP_R2

open Set Function
namespace EMClassification
noncomputable section

/-- The written radial normal tube uses the exact affine geodesic,
not just a smooth family of its endpoints. The scale appears exactly
in the initial tangent; the position is unchanged by rescaling. -/
theorem ActualChartIVP.exp_radial_eq_true_unitArc
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (hG : RegularSpray G O)
    {p : GeodesicState} (hp : p ∈ A.domain) {r : ℝ} (hr : r ∈ Icc (-1:ℝ) 1)
    (hrp : geodesicStateScale r p ∈ A.domain) :
    A.exp (geodesicStateScale r p) = (A.unitArc p r).1 := by
  let f := A.unitArc (geodesicStateScale r p)
  let g := fun s => geodesicStateScale r (A.unitArc p (r*s))
  have hS : MapsTo (fun t : ℝ => r*t) (Icc (0:ℝ) 1) (Icc (-1:ℝ) 1) := by
    intro t ht
    constructor
    · have h1 : (-1:ℝ)*t ≤ r*t := mul_le_mul_of_nonneg_right hr.1 ht.1
      linarith only [h1,ht.2]
    · have h1 : r*t ≤ (1:ℝ)*t := mul_le_mul_of_nonneg_right hr.2 ht.1
      linarith only [h1,ht.2]
  have hf : TrueGeodesicArc G O f (Icc (0:ℝ) 1) := by
    intro s hs
    exact A.unitArc_true hrp s ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hs.1,hs.2⟩
  have hg : TrueGeodesicArc G O g (Icc (0:ℝ) 1) :=
    trueGeodesicArc_scale G O _ _ _ r (A.unitArc_true hp) hS
  have h0 : f 0 = g 0 := by simp only [f,g,mul_zero,A.unitArc_zero]
  have h1 := trueGeodesicArc_unique hG hf hg h0 (show (1:ℝ) ∈ Icc 0 1 by exact ⟨zero_le_one,le_rfl⟩)
  have h1' := congrArg Prod.fst h1
  change (A.unitArc (geodesicStateScale r p) 1).1 =
    (geodesicStateScale r (A.unitArc p (r*1))).1 at h1'
  rw [A.unitArc_one hrp,mul_one,geodesicStateScale_apply] at h1'
  exact h1'

end
end EMClassification
#print axioms EMClassification.ActualChartIVP.exp_radial_eq_true_unitArc