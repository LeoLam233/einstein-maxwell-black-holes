import DOC_ACTUAL_CUT_PROJECTION_TRANSVERSE_R2

open Set
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualCutWrittenLocalInverse
    (H : ClassificationInput (M:=M) (S:=S)) (x : S)
    (out : H.cut.inclusion x ∈ H.outside)
    (timelike : FutureTimelike H.g H.timeDirection (H.cut.inclusion x) (H.T (H.cut.inclusion x))) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ ψ : M → OrbitSpace H.flow H.outside,
      (∀ p : H.outside, ψ p.val = H.actualOrbitProjection p) ∧
      let e := extChartAt CutModel x
      let d := extChartAt CutModel (ψ (H.cut.inclusion x))
      ∃ K : OpenPartialHomeomorph SpaceModel SpaceModel,
        e x ∈ K.source ∧ d (ψ (H.cut.inclusion x)) ∈ K.target ∧
        (∀ z, K z = d (ψ (H.cut.inclusion (e.symm z)))) ∧
        ContDiffAt ℝ ∞ K.symm (d (ψ (H.cut.inclusion x))) := by
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  obtain ⟨ψ,read,sm,bj⟩ := H.actualCutProjection_transverse x out timelike
  let f := ψ ∘ H.cut.inclusion
  let e := extChartAt CutModel x
  let d := extChartAt CutModel (f x)
  let W : SpaceModel → SpaceModel := writtenInExtChartAt CutModel CutModel x f
  let B : SpaceModel →L[ℝ] SpaceModel := mfderiv CutModel CutModel f x
  let L : SpaceModel ≃L[ℝ] SpaceModel := (LinearEquiv.ofBijective B.toLinearMap bj).toContinuousLinearEquiv
  have hb : L.toContinuousLinearMap = B := by ext y; rfl
  have rangeSelf : range CutModel = (univ : Set SpaceModel) := by simp [CutModel]
  have hC : ContDiffAt ℝ ∞ W (e x) := by
    have hc := (contMDiffAt_iff.mp sm).2
    rw [rangeSelf,contDiffWithinAt_univ] at hc
    exact hc
  have hD : HasFDerivAt W L.toContinuousLinearMap (e x) := by
    have h := (sm.mdifferentiableAt (by simp)).hasMFDerivAt.2
    change HasFDerivWithinAt W _ (range CutModel) (e x) at h
    rw [rangeSelf,hasFDerivWithinAt_univ] at h
    rw [hb]
    exact h
  let K := hC.toOpenPartialHomeomorph W hD (by simp)
  have hc : W (e x) = d (f x) := by
    change d (f (e.symm (e x))) = d (f x)
    rw [e.left_inv (mem_extChartAt_source x)]
  have hs : e x ∈ K.source := hC.mem_toOpenPartialHomeomorph_source hD (by simp)
  have ht : d (f x) ∈ K.target := hc ▸ hC.image_mem_toOpenPartialHomeomorph_target hD (by simp)
  have hinv : ContDiffAt ℝ ∞ K.symm (d (f x)) := hc ▸ hC.to_localInverse hD (by simp)
  exact ⟨ψ,read,K,hs,ht,fun _ => rfl,hinv⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualCutWrittenLocalInverse
