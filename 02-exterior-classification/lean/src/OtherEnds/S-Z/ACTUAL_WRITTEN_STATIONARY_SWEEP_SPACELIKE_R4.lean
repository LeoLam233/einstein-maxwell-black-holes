import TOD6_OTHER_END_ACTUAL_NATIVE_SWEPT_PLANE_POSITIVE_R3
import TOD6_OTHER_END_ACTUAL_WRITTEN_SWEPT_PLANE_JET_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The exact written original stationary sweep is an immersion
with strictly spacelike image. Its spatial directions are in the
kernel of the same actual physical plane covector. -/
theorem ClassificationInput.other_end_actual_native_written_stationary_sweep_is_spacelike
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside)
    (P : SpaceModel →L[ℝ] ℝ) (c : P.ker → SpaceTimeModel) (q : P.ker)
    (hc : ContDiffAt ℝ ∞ c q) (h0 : c q = extChartAt STModel p.val p.val)
    (B : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel →ₗ[ℝ] ℝ)
    (G : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) (hG : ∀ u v, G u v = G v u)
    (hPos : ∀ u ≠ 0, 0 < G u u)
    (J : SpaceModel →L[ℝ] SpaceTimeModel) (n : SpaceTimeModel)
    (N : ℝ) (Y ν : SpaceModel)
    (hUnit : B n n = -1) (hOrth : ∀ u, B n (J u) = 0)
    (hPull : ∀ u v, B (J u) (J v) = G u v)
    (hT : H.actualFlowboxChartVelocity p = N • n + J Y)
    (hν : G ν ν = 1) (hMargin : |N| < G Y ν)
    (hPlane : ∀ w : P.ker, G ν w.val = 0)
    (hRead : ∀ w : P.ker, fderiv ℝ c q w = J w.val) :
    let Q := fun z : ℝ × P.ker => H.actualFlowboxWritten p (z.1,c z.2)
    let D := fderiv ℝ Q (0,q)
    ContDiffAt ℝ ∞ Q (0,q) ∧ Injective D ∧ ∀ z ≠ 0, 0 < B (D z) (D z) := by
  obtain ⟨hSmooth,hJet⟩ := H.other_end_actual_written_swept_plane_jet p c q hc h0

  let D := fderiv ℝ (fun z : ℝ × P.ker => H.actualFlowboxWritten p (z.1,c z.2)) (0,q)
  have hP (z : ℝ × P.ker) (hz : z ≠ 0) : 0 < B (D z) (D z) := by

    have hD : D z = z.1 • H.actualFlowboxChartVelocity p + J z.2.val := (hJet z).trans
      (congrArg (fun a => z.1 • H.actualFlowboxChartVelocity p + a) (hRead z.2))
    rw [hD]
    apply other_end_same_native_swept_plane_tangent_is_spacelike B G hB hG hPos J n
      (H.actualFlowboxChartVelocity p) N Y ν hUnit hOrth hPull hT hν hMargin _ (hPlane z.2)
    by_contra! hh
    apply hz
    exact Prod.ext hh.1 (Subtype.ext hh.2)
  refine ⟨hSmooth,?_,hP⟩
  change Injective D
  intro z w hzw
  by_contra hn
  have h := hP (z-w) (sub_ne_zero.mpr hn)
  rw [map_sub,hzw,sub_self,map_zero] at h
  exact (lt_irrefl 0) h


end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_written_stationary_sweep_is_spacelike