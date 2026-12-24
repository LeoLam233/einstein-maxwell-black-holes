import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import TOD6_AFFINE_WRITTEN_ISOMETRY

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem horizon_actual_affine_written_Lorentz_frame
    (g : MetricField M) (hLor : LorentzSignature g) (p : M)
    (z₀ x : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hx : z₀+L x ∈ (extChartAt STModel p).target) :
    let B := chartB (nullFluxBoxMetric (coordTensor g p) z₀ L) x
    ∃ E : SpaceTimeModel ≃L[ℝ] SpaceTimeModel, ∀ u v,
      B u v = -((E u) 0*(E v) 0) + ∑ i : Fin 3, (E u) i.succ*(E v) i.succ := by
  dsimp only
  let e := extChartAt STModel p
  let z := z₀+L x
  let q := e.symm z
  have hq : q ∈ e.source := e.map_target hx
  obtain ⟨A,hA⟩ := hLor q
  have hD : (show TVec q →L[ℝ] SpaceTimeModel from
      mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e q).IsInvertible :=
    isInvertible_mfderiv_extChartAt (I:=STModel) (x:=p) hq
  obtain ⟨D,hD⟩ := hD
  let E := L.trans (D.symm.trans A)
  refine ⟨E,?_⟩
  intro u v
  rw [nullFluxBoxMetric_bilinear,chartB_physical]
  let J : SpaceTimeModel →L[ℝ] TVec q := mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm z
  have hRead (w : SpaceTimeModel) : J (L w) = D.symm (L w) := by
    have hd := congrArg (fun B : TVec q →L[ℝ] SpaceTimeModel => B (D.symm (L w))) hD
    have hh : D (D.symm (L w)) = L w := D.apply_symm_apply _
    change D (D.symm (L w)) = _ at hd
    rw [hh] at hd
    exact (congrArg J hd).trans
      (physicalTangent_chart_right_inverse p z hx (D.symm (L w)))
  change g q (J (L u)) (J (L v)) = _
  rw [hRead,hRead,hA]
  rfl

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_written_Lorentz_frame
