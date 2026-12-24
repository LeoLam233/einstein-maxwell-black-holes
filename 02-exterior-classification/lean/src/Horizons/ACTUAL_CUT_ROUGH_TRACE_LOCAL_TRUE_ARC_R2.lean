import TOD6_HORIZON_ACTUAL_RECOVERED_AFFINE_INTERIOR_UNIT_ARC_R2
import TOD6_HORIZON_ACTUAL_CUT_AFFINE_RATIO_LIPSCHITZ_FROM_LOG_R2
import TOD6_HORIZON_ACTUAL_AC_LOG_SAME_AFFINE_RAY
import TOD2_WEDGE_INNER_BALL_R3

open Set Filter Function Metric
open scoped Topology Manifold RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A genuine rough curve in the actual cut closure has, locally at
each positive interior time, one original true affine chart arc
and the original Lipschitz clock recovered from its physical log. -/
theorem ClassificationInput.actual_cut_rough_trace_same_local_true_affine_arc
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (hG : RegularSpray (coordTensor H.g p) O)
    (c : ℝ → SpaceTimeModel) {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hC : ChartLipschitzCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p) z B.r c a b)
    (hCut : ∀ s ∈ Icc a b, (extChartAt STModel p).symm (c s) ∈ closure (range H.cut.inclusion))
    (hDist : ∀ s ∈ Ioo a b, c a ≠ c s) :
    let v := B.log (c a) (c t)
    let L := InnerProductSpace.toDual ℝ SpaceTimeModel v
    let ρ := fun s => L (B.log (c a) (c s)) / L v
    let τ := fun s => ρ s/2
    let I := A.unitArc (c a,(2:ℝ) • v)
    (∃ N : NNReal, LipschitzOnWith N τ (Icc a b)) ∧
      τ t = (1:ℝ)/2 ∧ TrueGeodesicArc (coordTensor H.g p) O I (Icc (-1:ℝ) 1) ∧
      ∀ᶠ s in 𝓝 t, B.log (c a) (c s) = ρ s • v ∧ τ s ∈ Ioo (-1:ℝ) 1 ∧ c s = (I (τ s)).1 := by
  dsimp only
  have hab : a ≤ b := ht.1.le.trans ht.2.le
  let v := B.log (c a) (c t)
  let L := InnerProductSpace.toDual ℝ SpaceTimeModel v
  let ρ := fun s => L (B.log (c a) (c s)) / L v
  let τ := fun s => ρ s/2
  have hxa : c a ∈ ball z B.r := hC.maps (left_mem_Icc.mpr hab)
  have hxt : c t ∈ ball z B.r := hC.maps (Ioo_subset_Icc_self ht)
  have hv : v ≠ 0 := by
    intro h
    apply hDist t ht
    have hv' : (c a, (0:SpaceTimeModel)) ∈ A.domain :=
      (B.src _ hxa _ (by simpa only [norm_zero] using B.δ_pos)).2
    have hh := B.log_right hxa hxt
    change A.exp (c a,v) = c t at hh
    rw [h,A.exp_zero hG hv'] at hh
    exact hh
  have hLv : 0 < L v := by
    change inner ℝ v v > 0
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  obtain ⟨K,hK⟩ := hC.lipschitz
  obtain ⟨R,hR,hRC⟩ := hC.buffer
  obtain ⟨⟨N,hN⟩,hρRead⟩ := B.actual_cut_affine_ratio_lipschitz_from_original_log
    hxa hR c (Icc a b) K hK hRC L v hLv.ne'
  let F : ℝ →L[ℝ] ℝ := ((2:ℝ)⁻¹) • ContinuousLinearMap.id ℝ ℝ
  have hτL : LipschitzOnWith (‖F‖₊*N) τ (Icc a b) := by
    have hE : (⇑F ∘ ρ) = τ := by
      funext z
      change F (ρ z) = ρ z / 2
      rw [show F (ρ z) = (2:ℝ)⁻¹ * ρ z by rfl,div_eq_mul_inv,mul_comm]
    rw [←hE]
    exact F.lipschitzWith.comp_lipschitzOnWith hN
  have htN : Icc a b ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have hρC : ContinuousAt ρ t := (hN.continuousOn t (Ioo_subset_Icc_self ht)).continuousAt htN
  have hρ₀ : ρ t = 1 := by
    change L v / L v = 1
    exact div_self hLv.ne'
  let lo := (a+t)/2
  let hi := (t+b)/2
  have hlo : a < lo := by dsimp [lo]; linarith only [ht.1]
  have hhi : hi < b := by dsimp [hi]; linarith only [ht.2]
  have hlow : lo < t := by dsimp [lo]; linarith only [ht.1]
  have hhigh : t < hi := by dsimp [hi]; linarith only [ht.2]
  obtain ⟨_,f,_,hf⟩ := H.actual_cut_AC_trace_same_affine_ray p ho B C c hab hC hCut hDist hlo hhi ⟨hlow,hhigh⟩
  have hSame : ∀ᶠ s in 𝓝 t, B.log (c a) (c s) = ρ s • v ∧ c s = A.endpoint (c a) (ρ s • v) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo lo hi from ⟨hlow,hhigh⟩)] with s hs
    obtain ⟨_,hl,he⟩ := hf s hs
    change B.log (c a) (c s) = f s • v at hl
    have hRho : ρ s = f s := hρRead s (f s) hl
    exact ⟨by rw [hRho]; exact hl, by rw [hRho]; exact he⟩
  obtain ⟨hArc,hArcRead⟩ := B.actual_recovered_affine_ray_has_interior_original_unit_arc
    hG hxa c ρ t v (B.velocity_small hxa hxt) hρC hρ₀ (hSame.mono (fun s hs => hs.2))
  exact ⟨⟨‖F‖₊*N,hτL⟩,by change τ t = (1:ℝ)/2; exact congrArg (fun a : ℝ => a/2) hρ₀,hArc,
    (hSame.and hArcRead).mono (fun _ hs => ⟨hs.1.1,hs.2.1,hs.2.2⟩)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_cut_rough_trace_same_local_true_affine_arc
