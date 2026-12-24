import TOD6_ACTUAL_WRITTEN_BILINEAR_FILTER
import TOD6_ACTUAL_STATIONARY_EXP

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Joint limiting physical exponential pullback, proven from
the actual geodesic IVP derivative and the true coefficient sum.
This covers each longitudinal or screen metric slot. -/
theorem actual_horizon_exp_pullback_slot_limit (p : M)
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target)
    {v : ℕ → GeodesicState} {v₀ : GeodesicState} (hv : Tendsto v atTop (𝓝 v₀))
    (hv₀ : v₀ ∈ A.domain)
    {a b : ℕ → GeodesicState} {a₀ b₀ : GeodesicState}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    let B := chartB (coordTensor H.g p)
    Tendsto (fun n => B (A.exp (v n)) (fderiv ℝ A.exp (v n) (a n)) (fderiv ℝ A.exp (v n) (b n)))
      atTop (𝓝 (B (A.exp v₀) (fderiv ℝ A.exp v₀ a₀) (fderiv ℝ A.exp v₀ b₀))) := by
  have hC : ContDiffAt ℝ (1+1) A.exp v₀ := (A.joint_regular hv₀).snd
  have hD : ContinuousAt (fderiv ℝ A.exp) v₀ := hC.fderiv_right_succ.continuousAt
  have hA : A.exp v₀ ∈ O := by
    rw [← A.unitArc_one hv₀]
    exact (A.unitArc_true hv₀ 1 ⟨by norm_num,le_rfl⟩).1
  have hUV {u : ℕ → GeodesicState} {u₀ : GeodesicState} (hu : Tendsto u atTop (𝓝 u₀)) :
      Tendsto (fun n => fderiv ℝ A.exp (v n) (u n)) atTop
        (𝓝 (fderiv ℝ A.exp v₀ u₀)) := by
    have hEval : Continuous (fun z : (GeodesicState →L[ℝ] SpaceTimeModel) × GeodesicState => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hEval.continuousAt.tendsto.comp ((hD.tendsto.comp hv).prodMk_nhds hu)
  exact H.actualWritten_chartB_eval_tendsto_filter p (hO hA)
    (hC.continuousAt.tendsto.comp hv) (hUV ha) (hUV hb)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_exp_pullback_slot_limit

