import TOD6_HORIZON_ACTUAL_AC_AFFINE_CLOCK_SPEED_PRODUCT
import GEODESIC_ACTUAL_NORMAL_RADIAL_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A recovered actual affine ray becomes an interior true IVP
arc, not an endpoint at parameter 1. Double the original log launch
and halve the ratio so the original same curve is read near time 1/2. -/
theorem ActualNormalBox.actual_recovered_affine_ray_has_interior_original_unit_arc
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    {A : ActualChartIVP G O z} (B : ActualNormalBox A)
    (hG : RegularSpray G O) {x : SpaceTimeModel} (hx : x ∈ ball z B.r)
    (c : ℝ → SpaceTimeModel) (ρ : ℝ → ℝ) (t : ℝ) (v : SpaceTimeModel)
    (hv : ‖v‖ < B.δ/2)
    (hρ : ContinuousAt ρ t) (hρ₀ : ρ t = 1)
    (hC : c =ᶠ[𝓝 t] (fun s => A.endpoint x (ρ s • v))) :
    let v₂ := (2:ℝ) • v
    let τ := fun s => ρ s/2
    let a := A.unitArc (x,v₂)
    TrueGeodesicArc G O a (Icc (-1:ℝ) 1) ∧
      (∀ᶠ s in 𝓝 t, τ s ∈ Ioo (-1:ℝ) 1 ∧ c s = (a (τ s)).1) := by
  dsimp only
  let v₂ := (2:ℝ) • v
  let τ := fun s => ρ s/2
  let a := A.unitArc (x,v₂)
  have hVel : ‖v₂‖ < B.δ := by
    simp only [v₂,norm_smul,Real.norm_eq_abs,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith only [hv]
  have ha : (x,v₂) ∈ A.domain := (B.src x hx _ hVel).2
  have hτ : ContinuousAt τ t := hρ.div_const 2
  have ht₀ : τ t = (1:ℝ)/2 := by simp only [τ,hρ₀]
  have ht : τ t ∈ Ioo (-1:ℝ) 1 := by rw [ht₀]; norm_num
  refine ⟨A.unitArc_true ha,?_⟩
  filter_upwards [hC,hτ.eventually (isOpen_Ioo.mem_nhds ht)] with s hs hτs
  refine ⟨hτs,?_⟩
  have hScale : τ s • v₂ = ρ s • v := by
    change (ρ s/2) • ((2:ℝ) • v) = ρ s • v
    rw [smul_smul]
    rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hArc := B.radial_path hG hx hVel (τ s) (Ioo_subset_Icc_self hτs)
  rw [hScale] at hArc
  exact hs.trans hArc

end
end EMClassification
#print axioms EMClassification.ActualNormalBox.actual_recovered_affine_ray_has_interior_original_unit_arc
