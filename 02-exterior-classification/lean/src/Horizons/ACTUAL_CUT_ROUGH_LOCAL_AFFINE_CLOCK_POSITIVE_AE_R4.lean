import TOD6_HORIZON_ACTUAL_CUT_ROUGH_TRACE_LOCAL_TRUE_ARC_R2
import TOD6_HORIZON_ACTUAL_AC_AFFINE_RATIO_POSITIVE_JET

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- On one real interval around a positive sample, the actual
affine clock of the same rough trace has positive derivative a.e. -/
theorem ClassificationInput.actual_cut_rough_local_affine_clock_positive_ae
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (hG : RegularSpray (coordTensor H.g p) O) (c : ℝ → SpaceTimeModel)
    {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hC : ChartLipschitzCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p) z B.r c a b)
    (hCut : ∀ s ∈ Icc a b, (extChartAt STModel p).symm (c s) ∈ closure (range H.cut.inclusion))
    (hDist : ∀ s ∈ Ioo a b, c a ≠ c s) :
    let u := fun s => B.log (c a) (c s)
    let L := InnerProductSpace.toDual ℝ SpaceTimeModel (u t)
    let τ := fun s => (L (u s) / L (u t))/2
    ∃ e > (0:ℝ), ball t e ⊆ Ioo a b ∧
      ∀ᵐ s ∂volume, s ∈ ball t e → ∃ v > (0:ℝ), HasDerivAt τ v s := by
  dsimp only
  let u := fun s => B.log (c a) (c s)
  let L := InnerProductSpace.toDual ℝ SpaceTimeModel (u t)
  let τ := fun s => (L (u s) / L (u t))/2
  obtain ⟨⟨N,hN⟩,hτ,_,_⟩ := H.actual_cut_rough_trace_same_local_true_affine_arc p ho B C hG c ht hC hCut hDist
  have hCS : ContinuousAt τ t :=
    ((show LipschitzOnWith N τ (Icc a b) from hN).continuousOn t (Ioo_subset_Icc_self ht)).continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  have hHalf : 0 < τ t := by change τ t = (1:ℝ)/2 at hτ; rw [hτ]; norm_num
  have hNear : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b ∧ 0 < τ s :=
    (show ∀ᶠ s in 𝓝 t, s ∈ Ioo a b from isOpen_Ioo.mem_nhds ht).and (hCS.eventually (Ioi_mem_nhds hHalf))
  obtain ⟨e,he,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨e,he,fun s hs => (hBall hs).1,?_⟩
  filter_upwards [H.actual_cut_AC_trace_prefix_radial_ae p ho B C c (ht.1.le.trans ht.2.le) hC hCut hDist] with s hJ hs
  obtain ⟨hI,hPos⟩ := hBall hs
  obtain ⟨k,hk,hD⟩ := hJ hI
  have hT := (((L.hasFDerivAt.comp_hasDerivAt s hD).div_const (L (u t))).div_const 2)
  refine ⟨k * τ s, mul_pos hk hPos,?_⟩
  simpa only [τ,u,L,Function.comp_apply,map_smul,smul_eq_mul,mul_div_assoc] using hT

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_cut_rough_local_affine_clock_positive_ae
