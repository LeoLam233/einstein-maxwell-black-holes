import TOD6_HORIZON_ACTUAL_SUPPORT_GRAPH_R2
import TOD6_HORIZON_EXTERIOR_GRAPH_ORDER

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The local inverse of the actual spatial projection preserves the
exclusion and hence gives a smooth upper support in the same graph
coordinates as the original horizon. -/
theorem horizon_local_upper_graph_parametrized
    {M : Type*} {D : Set M} (X : ℝ × SpaceModel → M)
    (b : SpaceModel → ℝ) (W : SpaceModel → SpaceTimeModel)
    (hW₀ : W 0 = 0) (hb₀ : b 0 = 0)
    (hW : ContDiffAt ℝ (1+1) W 0)
    (hInject : Injective (fderiv ℝ (nullAreaGraphProjection ∘ W) 0))
    (hSide : ∀ᶠ u : ℝ × SpaceModel in 𝓝 (0,0), X u ∈ D ↔ u.1 < b u.2)
    (hOff : ∀ᶠ x : SpaceModel in 𝓝 0, X (W x 0,nullAreaGraphProjection (W x)) ∉ D) :
    ∃ e : OpenPartialHomeomorph SpaceModel SpaceModel,
      (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ W ∧
      (0 : SpaceModel) ∈ e.source ∧ e 0 = 0 ∧
      ∃ w : SpaceModel → ℝ, w = (fun y => W (e.symm y) 0) ∧
      ContDiffAt ℝ (1+1) w 0 ∧ w 0 = b 0 ∧
      (∀ y ∈ e.target, W (e.symm y) = fluxBoxFrame 1 (by norm_num) (w y,y)) ∧
      ∀ᶠ y in 𝓝 0, b y ≤ w y := by
  obtain ⟨e,he,hSrc,hEinv,hImg⟩ := horizon_upper_support_graph_at hW hInject
  have he₀ : e 0 = 0 := by rw [congrFun he 0]; simp [hW₀]
  have heInv₀ : e.symm 0 = 0 := by
    calc
      e.symm 0 = e.symm (e 0) := congrArg e.symm he₀.symm
      _ = 0 := e.left_inv hSrc
  have hTar : (0 : SpaceModel) ∈ e.target := he₀ ▸ e.map_source hSrc
  have hC : ContinuousAt e.symm (0 : SpaceModel) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hTar)
  let w : SpaceModel → ℝ := fun y => W (e.symm y) 0
  have hE' : ContDiffAt ℝ (1+1) e.symm 0 := by
    change ContDiffAt ℝ (1+1) e.symm ((nullAreaGraphProjection ∘ W) 0) at hEinv
    simpa [hW₀] using hEinv
  have hWI : ContDiffAt ℝ (1+1) (W ∘ e.symm) 0 :=
    (show ContDiffAt ℝ (1+1) W (e.symm 0) by rwa [heInv₀]).comp 0 hE'
  have hw : ContDiffAt ℝ (1+1) w 0 := by
    change ContDiffAt ℝ (1+1) ((axisRead 0) ∘ W ∘ e.symm) 0
    exact (axisRead 0).contDiff.contDiffAt.comp 0 hWI
  refine ⟨e,he,hSrc,he₀,w,rfl,hw,by simp [w,heInv₀,hW₀,hb₀],hImg,?_⟩
  have hτ : Tendsto e.symm (𝓝 (0 : SpaceModel)) (𝓝 (0 : SpaceModel)) := by
    simpa only [heInv₀] using hC.tendsto
  have hOff' := hτ.eventually hOff
  have hPair : ContinuousAt (fun y : SpaceModel => (w y,y)) 0 :=
    hw.continuousAt.prodMk continuousAt_id
  have hw₀ : w 0 = 0 := by simp [w,heInv₀,hW₀]
  have hPairT : Tendsto (fun y : SpaceModel => (w y,y)) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [hw₀] using hPair.tendsto
  have hSide' := hPairT.eventually hSide
  filter_upwards [hOff',hSide',e.open_target.mem_nhds hTar] with y hO hS hy
  have hR : nullAreaGraphProjection (W (e.symm y)) = y := by
    have hh := e.right_inv hy
    rwa [congrFun he (e.symm y)] at hh
  exact le_of_not_gt (fun hh => hO (by rw [hR]; exact hS.mpr hh))

end
end EMClassification
#print axioms EMClassification.horizon_local_upper_graph_parametrized
