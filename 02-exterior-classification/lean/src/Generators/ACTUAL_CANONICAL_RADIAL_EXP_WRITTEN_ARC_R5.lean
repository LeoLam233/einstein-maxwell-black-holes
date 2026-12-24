import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_RADIAL_AFFINE_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_PHASE_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open ClassificationInput in
omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in theorem phaseOut_geodesicStateScale_true_tangent (p : M) (u : GeodesicState) (r : ℝ) :
    phaseOut p (geodesicStateScale r u) = ((phaseOut p u).1,r • (phaseOut p u).2) := by
  rw [geodesicStateScale_apply]
  apply Prod.ext
  · rfl
  · change mfderiv STModel STModel (extChartAt STModel p).symm u.1 (r • u.2) = _
    exact map_smul _ _ _

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Radial lines of the single canonical physical exponential carry
the actual affine clock. This works throughout the written room on
both sides, not just for the zero-radius jet. -/
theorem actual_canonical_radial_exp_written_arc
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target) (hG : RegularSpray (coordTensor H.g p) O)
    {u : GeodesicState} (hu : u ∈ A.domain) (I : Set ℝ) (hI : I ⊆ Icc (-1:ℝ) 1)
    (hDom : ∀ r ∈ I, geodesicStateScale r u ∈ A.domain) :
    let γ := fun r => H.actualExpBase (phaseOut p (geodesicStateScale r u))
    let c := A.unitArc u
    (∀ r ∈ I, γ r ∈ (extChartAt STModel p).source ∧ extChartAt STModel p (γ r) = (c r).1) ∧
      TrueGeodesicArc (coordTensor H.g p) O c I := by
  dsimp only
  refine ⟨?_,fun r hr => A.unitArc_true hu r (hI hr)⟩
  intro r hr
  let e := extChartAt STModel p
  have hSrc : (A.unitArc u r).1 ∈ e.target := hO (A.unitArc_true hu r (hI hr)).1
  rw [H.actualExpBase_eq_written_launch p A hO (hDom r hr),
    A.exp_radial_eq_true_unitArc hG hu (hI hr) (hDom r hr)]
  exact ⟨e.map_target hSrc,e.right_inv hSrc⟩

theorem actual_canonical_radial_exp_has_written_velocity
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target) (hG : RegularSpray (coordTensor H.g p) O)
    {u : GeodesicState} (hu : u ∈ A.domain) (I : Set ℝ) (hI : I ⊆ Icc (-1:ℝ) 1)
    (hDom : ∀ r ∈ I, geodesicStateScale r u ∈ A.domain) {r : ℝ} (hr : I ∈ 𝓝 r) :
    HasDerivAt (fun s => extChartAt STModel p
      (H.actualExpBase (phaseOut p (geodesicStateScale s u)))) (A.unitArc u r).2 r := by
  obtain ⟨hEq,hArc⟩ := H.actual_canonical_radial_exp_written_arc p A hO hG hu I hI hDom
  apply (hArc.position_jet (mem_of_mem_nhds hr)).congr_of_eventuallyEq
  filter_upwards [hr] with s hs
  exact (hEq s hs).2

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_canonical_radial_exp_written_arc
#print axioms EMClassification.ClassificationInput.actual_canonical_radial_exp_has_written_velocity
