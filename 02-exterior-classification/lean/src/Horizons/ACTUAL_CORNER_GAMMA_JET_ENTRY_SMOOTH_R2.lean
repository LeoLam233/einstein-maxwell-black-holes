import TOD6_HORIZON_ACTUAL_WEDGE_GRAPH_ROW_NORMS
import TOD4_GRAPH_ACTUAL_TOTALLY_GEODESIC_HESSIAN_SMOOTH_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

abbrev OriginalCornerFirstJet := SpaceModel × ℝ × (SpaceModel →L[ℝ] ℝ)
abbrev OriginalCornerHessSlot := SpaceModel →L[ℝ] SpaceModel →L[ℝ] ℝ

/-- The true chart Christoffel formula in one pair of fixed coordinate
basis directions, evaluated at the full current value and slope. -/
def originalCornerGammaJetEntry (Γ : SpaceTimeModel → ConnectionSlot)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (i j : Ix3)
    (J : OriginalCornerFirstJet) : ℝ :=
  let u := L (J.2.2 (endUnitAxis i),endUnitAxis i)
  let v := L (J.2.2 (endUnitAxis j),endUnitAxis j)
  let w := L.symm (Γ (L (J.2.1,J.1)) u v)
  Neg.neg (w.1-J.2.2 w.2)

theorem original_corner_gamma_first_jet_entry_is_smooth
    (Γ : SpaceTimeModel → ConnectionSlot) (hΓ : ContDiff ℝ ∞ Γ)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (i j : Ix3) :
    ContDiff ℝ ∞ (originalCornerGammaJetEntry Γ L i j) := by
  have hPoint : ContDiff ℝ ∞ (fun J : OriginalCornerFirstJet => L (J.2.1,J.1)) :=
    L.contDiff.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst)
  have hRow : ContDiff ℝ ∞ (fun J : OriginalCornerFirstJet => J.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hAxis (i : Ix3) : ContDiff ℝ ∞
      (fun J : OriginalCornerFirstJet => L (J.2.2 (endUnitAxis i),endUnitAxis i)) :=
    L.contDiff.comp ((hRow.clm_apply contDiff_const).prodMk contDiff_const)
  have hW : ContDiff ℝ ∞ (fun J : OriginalCornerFirstJet =>
      L.symm (Γ (L (J.2.1,J.1))
        (L (J.2.2 (endUnitAxis i),endUnitAxis i)) (L (J.2.2 (endUnitAxis j),endUnitAxis j)))) :=
    L.symm.contDiff.comp (((hΓ.comp hPoint).clm_apply (hAxis i)).clm_apply (hAxis j))
  exact (hW.fst.sub (hRow.clm_apply hW.snd)).neg

end
end EMClassification
#print axioms EMClassification.original_corner_gamma_first_jet_entry_is_smooth
