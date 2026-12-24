import TOD6_HORIZON_PHYSICAL_TEST_WRITE_SMOOTH_READ

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem horizon_affine_open_ball_image
    (p : M) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {r : ℝ} (hr : 0 < r) :
    let e := extChartAt STModel p
    let z := e p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
    let X := e.symm ∘ F
    let B := ball (0 : SpaceTimeModel) r
    (∀ y ∈ B, F y ∈ e.target) →
    IsOpen (X '' B) ∧ p ∈ X '' B := by
  dsimp only
  intro hB
  let e := extChartAt STModel p
  let z := e p
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
  let X := e.symm ∘ F
  let B := ball (0 : SpaceTimeModel) r
  have hEq : X '' B = e.source ∩ e ⁻¹' (F '' B) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨e.map_target (hB y hy),y,hy,?_⟩
      change F y = e (e.symm (F y))
      exact (e.right_inv (hB y hy)).symm
    · rintro ⟨hx,y,hy,hEq'⟩
      refine ⟨y,hy,?_⟩
      change e.symm (F y) = x
      rw [hEq',e.left_inv hx]
  constructor
  · change IsOpen (X '' B)
    rw [hEq]
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hxS,hxT⟩
    have hOpen : IsOpen (F '' B) := F.isOpenMap _ isOpen_ball
    have hC : ContinuousAt e x := (continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hxS)
    exact inter_mem ((isOpen_extChartAt_source p).mem_nhds hxS)
      (hC.tendsto.eventually (hOpen.mem_nhds hxT))
  · refine ⟨0,mem_ball_self hr,?_⟩
    change e.symm (z+L 0) = p
    rw [map_zero,add_zero]
    exact e.left_inv (mem_extChartAt_source p)

end
end EMClassification
#print axioms EMClassification.horizon_affine_open_ball_image