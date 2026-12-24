import TOD6_HORIZON_ACTUAL_CORNER_TRUE_TRANSVERSE_LIP_EMBEDDING

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Restrict the actual smooth edge parameter to the genuine codimension
one transversal, yielding the same original physical corner immersed
and locally injectively parametrized by a two-dimensional space. -/
theorem horizon_corner_actual_smooth_lip_restricts_to_true_transverse_embedding
    (p : M) (z : SpaceTimeModel) (F : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (e : SpaceModel) (he : ‖e‖ = 1) (a u : SpaceModel → ℝ)
    (ha : ContDiffAt ℝ ∞ a 0) (hu : ContDiffAt ℝ ∞ u 0)
    (hz : z+F (u 0,a 0 • e) ∈ (extChartAt STModel p).target) :
    let V := OriginalCornerTransversePlane e
    let X := fun y : V => z+F (u (y:SpaceModel),(y:SpaceModel)+a (y:SpaceModel) • e)
    ∃ W : Set V, IsOpen W ∧ (0:V) ∈ W ∧ MapsTo X W (extChartAt STModel p).target ∧
      ContDiffAt ℝ ∞ X 0 ∧ Injective (fderiv ℝ X 0) ∧
      InjOn (fun y => (extChartAt STModel p).symm (X y)) W := by
  dsimp only
  let V := OriginalCornerTransversePlane e
  let A := V.subtypeL
  let Z := fun y : V => z+F (u (A y),A y+a (A y) • e)
  have hA : ContDiffAt ℝ ∞ A (0:V) := A.contDiff.contDiffAt
  have ha' : ContDiffAt ℝ ∞ (a ∘ A) (0:V) := (by simpa only [map_zero] using ha : ContDiffAt ℝ ∞ a (A 0)).comp 0 hA
  have hu' : ContDiffAt ℝ ∞ (u ∘ A) (0:V) := (by simpa only [map_zero] using hu : ContDiffAt ℝ ∞ u (A 0)).comp 0 hA
  have hZ : ContDiffAt ℝ ∞ Z (0:V) :=
    contDiffAt_const.add (F.contDiff.contDiffAt.comp 0
      (hu'.prodMk (hA.add (ha'.smul contDiffAt_const))))
  have hz₀ : Z 0 ∈ (extChartAt STModel p).target := by
    simpa only [Z,map_zero,zero_add] using hz
  have hN : ∀ᶠ y in 𝓝 (0:V), Z y ∈ (extChartAt STModel p).target :=
    hZ.continuousAt.tendsto.eventually ((isOpen_extChartAt_target p).mem_nhds hz₀)
  obtain ⟨W,hW,hWo,hw0⟩ := _root_.mem_nhds_iff.mp hN
  refine ⟨W,hWo,hw0,hW,hZ,?_,?_⟩
  · exact horizon_corner_true_transverse_lip_written_differential_injective z F e he (a ∘ A) (u ∘ A) 0
      (ha'.differentiableAt (by simp)) (hu'.differentiableAt (by simp))
  · exact horizon_corner_true_transverse_lip_physical_injOn p z F e he (a ∘ A) (u ∘ A) W hW

end
end EMClassification
#print axioms EMClassification.horizon_corner_actual_smooth_lip_restricts_to_true_transverse_embedding
