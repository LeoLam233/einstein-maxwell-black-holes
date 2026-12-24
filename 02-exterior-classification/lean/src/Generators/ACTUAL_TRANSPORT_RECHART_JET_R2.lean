import TOD6_HORIZON_GENERATOR_ACTUAL_AUGMENTED_TRANSPORT_FIELD_R3
import RAY_ACTUAL_PHASE_JET_R2

open Set Function Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The transported auxiliary vector uses the very same actual
connection under a change of writing chart. An affine time change
is not introduced by this rechart. -/
theorem horizon_generator_covariant_vector_rechart_jet
    (G H : Cov2) {f : SpaceTimeModel → SpaceTimeModel}
    {γ K : ℝ → SpaceTimeModel} {s : ℝ} {u d : SpaceTimeModel}
    (hf : ContDiffAt ℝ (1+1) f (γ s))
    (hC : ConnectionMap G H f (γ s))
    (hG : MetricConnectionAt G (γ s))
    (hH : MetricConnectionAt H (f (γ s)))
    (hγ : HasDerivAt γ u s) (hK : HasDerivAt K d s) :
    ∃ D : SpaceTimeModel,
      HasDerivAt (fun t => fderiv ℝ f (γ t) (K t)) D s ∧
      D + chartGamma H (f (γ s)) (fderiv ℝ f (γ s) u) (fderiv ℝ f (γ s) (K s)) =
        fderiv ℝ f (γ s) (d + chartGamma G (γ s) u (K s)) := by
  let z : GeodesicState := (γ s,K s)
  let v : GeodesicState := (u,d)
  let D := (stateMapJet f z v).2
  have h := stateMap_jet hf (hγ.prodMk hK) (show (γ s,K s) = z from rfl)
  have he := hC.covariant (z:=z) hG hH v
  refine ⟨D,h.snd,?_⟩
  change D + chartGamma H (f (γ s)) (fderiv ℝ f (γ s) (K s)) (fderiv ℝ f (γ s) u) =
    fderiv ℝ f (γ s) (d + chartGamma G (γ s) (K s) u) at he
  rw [hG.torsion (K s) u,hH.torsion (fderiv ℝ f (γ s) (K s)) (fderiv ℝ f (γ s) u)] at he
  exact he

end
end EMClassification
#print axioms EMClassification.horizon_generator_covariant_vector_rechart_jet