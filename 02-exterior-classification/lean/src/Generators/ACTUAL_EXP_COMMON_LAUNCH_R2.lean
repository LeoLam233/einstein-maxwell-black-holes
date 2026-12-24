import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_TUBE_LOCAL_INVERSE
import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2

open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Two true short geodesic IVPs written in one actual chart agree
on their common launch domain, even if centered at different points
or constructed with different coordinate boxes/cutoffs. -/
theorem ActualChartIVP.exp_eq_on_actual_common_launch
    {G : Cov2} {O P : Set SpaceTimeModel} {z w : SpaceTimeModel}
    (A : ActualChartIVP G O z) (B : ActualChartIVP G P w)
    (hG : RegularSpray G (O ∪ P))
    {q : GeodesicState} (hA : q ∈ A.domain) (hB : q ∈ B.domain) :
    A.exp q = B.exp q := by
  have h₁ : TrueGeodesicArc G (O ∪ P) (A.unitArc q) (Icc (0:ℝ) 1) := by
    intro t ht
    have h := A.unitArc_true hA t ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2⟩
    exact ⟨Or.inl h.1,h.2⟩
  have h₂ : TrueGeodesicArc G (O ∪ P) (B.unitArc q) (Icc (0:ℝ) 1) := by
    intro t ht
    have h := B.unitArc_true hB t ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2⟩
    exact ⟨Or.inr h.1,h.2⟩
  have hzero : A.unitArc q 0 = B.unitArc q 0 := by
    rw [A.unitArc_zero,B.unitArc_zero]
  have h1 := trueGeodesicArc_unique hG h₁ h₂ hzero
    (show (1:ℝ) ∈ Icc 0 1 from ⟨by norm_num,le_rfl⟩)
  exact (A.unitArc_one hA).symm.trans
    ((congrArg Prod.fst h1).trans (B.unitArc_one hB))

/-- Therefore the same physical exponential has its canonical rest
differential at every neighboring basepoint, not only its cutoff center. -/
theorem ActualChartIVP.exp_deriv_neighboring_rest
    {G : Cov2} {O P : Set SpaceTimeModel} {z w : SpaceTimeModel}
    (A : ActualChartIVP G O z) (B : ActualChartIVP G P w)
    (hG : RegularSpray G (O ∪ P)) (h : (w,0) ∈ A.domain) :
    HasFDerivAt A.exp
      (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel +
        ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel) (w,0) := by
  apply B.exp_deriv_rest.congr_of_eventuallyEq
  filter_upwards [A.domain_open.mem_nhds h,B.domain_open.mem_nhds B.domain_mem] with q hA hB
  exact A.exp_eq_on_actual_common_launch B hG hA hB

end
end EMClassification
#print axioms EMClassification.ActualChartIVP.exp_eq_on_actual_common_launch
#print axioms EMClassification.ActualChartIVP.exp_deriv_neighboring_rest