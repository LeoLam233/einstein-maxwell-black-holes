import RAY_ACTUAL_FLIGHT_R2
import GEODESIC_ACTUAL_AFFINE_TIME_SCALE

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

theorem geodesicStateScale_mul_action (r s : ℝ) (z : GeodesicState) :
    geodesicStateScale r (geodesicStateScale s z) = geodesicStateScale (r*s) z :=
  Prod.ext rfl (smul_smul r s z.2)

theorem geodesicStateScale_one_action (z : GeodesicState) :
    geodesicStateScale 1 z = z :=
  Prod.ext rfl (one_smul ℝ z.2)

noncomputable section
namespace ActualChartIVP
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel} (A : ActualChartIVP G O z)

def reverseAt (u : ℝ × GeodesicState) : GeodesicState :=
  geodesicStateScale (-u.1⁻¹) (A.walk (geodesicStateScale (-u.1) u.2))

theorem stateScale_joint (r : ℝ × GeodesicState → ℝ) (u : ℝ × GeodesicState → GeodesicState)
    {x : ℝ × GeodesicState} (hr : ContDiffAt ℝ (1+1) r x) (hu : ContDiffAt ℝ (1+1) u x) :
    ContDiffAt ℝ (1+1) (fun y => geodesicStateScale (r y) (u y)) x :=
  hu.fst.prodMk (hr.smul hu.snd)

theorem reverseAt_smooth {u : ℝ × GeodesicState} (ht : 0 < u.1)
    (hu : geodesicStateScale (-u.1) u.2 ∈ A.domain) :
    ContDiffAt ℝ (1+1) A.reverseAt u := by
  let g := fun y : ℝ × GeodesicState => geodesicStateScale (-y.1) y.2
  change ContDiffAt ℝ (1+1)
    (fun y : ℝ × GeodesicState => geodesicStateScale (-y.1⁻¹) ((A.walk ∘ g) y)) u
  have hg : ContDiffAt ℝ (1+1) g u :=
    stateScale_joint _ _ contDiffAt_fst.neg contDiffAt_snd
  exact stateScale_joint _ _ (contDiffAt_fst.inv ht.ne').neg ((A.walk_smooth hu).comp u hg)

theorem reverseAt_arc {u : ℝ × GeodesicState} (ht : 0 < u.1)
    (hu : geodesicStateScale (-u.1) u.2 ∈ A.domain) :
    ∃ c : ℝ → GeodesicState, TrueGeodesicArc G O c (Icc 0 u.1) ∧
      c 0 = A.reverseAt u ∧ c u.1 = u.2 := by
  let v := geodesicStateScale (-u.1) u.2
  have h₀ : TrueGeodesicArc G O (A.unitArc v) (Icc 0 1) :=
    fun s hs => A.unitArc_true hu s ⟨(by linarith [hs.1]),hs.2⟩
  have hm : MapsTo (fun s : ℝ => u.1⁻¹ * s) (Icc 0 u.1) (Icc 0 1) := by
    intro s hs
    exact ⟨mul_nonneg (inv_nonneg.mpr ht.le) hs.1, by
      calc
        u.1⁻¹ * s ≤ u.1⁻¹ * u.1 := mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr ht.le)
        _ = 1 := inv_mul_cancel₀ ht.ne'⟩
  refine ⟨_,trueGeodesicArc_scale _ _ _ _ _ _ h₀.reverse hm,?_,?_⟩
  · rw [mul_zero,sub_zero,geodesicStateScale_mul_action,mul_neg_one]
    rfl
  · rw [inv_mul_cancel₀ ht.ne',sub_self,A.unitArc_zero,
      geodesicStateScale_mul_action,mul_neg_one]
    dsimp only [v]
    rw [geodesicStateScale_mul_action,neg_mul_neg,inv_mul_cancel₀ ht.ne',
      geodesicStateScale_one_action]

end ActualChartIVP
end
end EMClassification

#print axioms EMClassification.geodesicStateScale_mul_action
#print axioms EMClassification.geodesicStateScale_one_action
#print axioms EMClassification.ActualChartIVP.stateScale_joint
#print axioms EMClassification.ActualChartIVP.reverseAt_smooth
#print axioms EMClassification.ActualChartIVP.reverseAt_arc
