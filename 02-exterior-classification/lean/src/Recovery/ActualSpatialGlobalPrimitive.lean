import TOD4_GLOBAL_PRIMITIVE_GERMS_R3
import DOC_ACTUAL_END_METRIC_READ_R3
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue

/-! The existing genuine discrete germ cover yields spatial developing
coordinate primitives, on the same simply connected open section.
This is the dimension-three physical lift, not a topology axiom. -/
namespace EMClassification.Tod3.Recovery
open EMClassification.Tod4 Set Filter
open scoped Manifold Topology
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
  [IsManifold CutModel 1 M]

theorem sameActualSpatialDifferential_germ
    (U : Set M) (hU : IsOpen U) (A : (y : M) → TangentSpace CutModel y →L[ℝ] ℝ)
    (f g : M → ℝ)
    (hf : ∀ y ∈ U, HasMFDerivAt CutModel RModel f y (A y))
    (hg : ∀ y ∈ U, HasMFDerivAt CutModel RModel g y (A y))
    (x : M) (hx : x ∈ U) :
    (fun y => f y - g y) =ᶠ[𝓝 x] fun _ => f x - g x := by
  let e := extChartAt CutModel x
  let z := e x
  let S := e.target ∩ e.symm ⁻¹' U
  have hxsource : x ∈ e.source := mem_extChartAt_source x
  have hzs : z ∈ S := ⟨e.map_source hxsource, by
    change e.symm (e x) ∈ U
    rwa [e.left_inv hxsource]⟩
  have hs : IsOpen S :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hs z hzs
  let v : SpaceModel → ℝ := fun y => f (e.symm y) - g (e.symm y)
  have hd (w : SpaceModel) (hw : w ∈ Metric.ball z r) : HasFDerivAt v (0 : SpaceModel →L[ℝ] ℝ) w := by
    have hW := hball hw
    have he := mdifferentiableWithinAt_extChartAt_symm (I:=CutModel) (x:=x) hW.1
    rw [show Set.range CutModel = Set.univ by simp [CutModel], mdifferentiableWithinAt_univ] at he
    have hp := (hf (e.symm w) hW.2).comp w he.hasMFDerivAt
    have hq := (hg (e.symm w) hW.2).comp w he.hasMFDerivAt
    let J : SpaceModel →L[ℝ] ℝ :=
      (A (e.symm w)).comp (mfderiv 𝓘(ℝ,SpaceModel) CutModel e.symm w)
    have hp' : HasFDerivAt (fun z => f (e.symm z)) J w := hp.hasFDerivAt
    have hq' : HasFDerivAt (fun z => g (e.symm z)) J w := hq.hasFDerivAt
    have hh : HasFDerivAt v (J-J) w := hp'.sub hq'
    rwa [sub_self] at hh
  have hbound (w : SpaceModel) (hw : w ∈ Metric.ball z r) :
      ‖fderiv ℝ v w - (0 : SpaceModel →L[ℝ] ℝ)‖ ≤ 0 := by
    rw [(hd w hw).fderiv, sub_zero, norm_zero]
  have hsame (w : SpaceModel) (hw : w ∈ Metric.ball z r) : v w = v z := by
    have hh := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy => (hd y hy).differentiableAt) hbound (Metric.mem_ball_self hr) hw
    have hn : ‖v w - v z‖ ≤ 0 := by simpa using hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  have he : ContinuousAt e x :=
    (continuousOn_extChartAt x).continuousAt ((isOpen_extChartAt_source x).mem_nhds hxsource)
  filter_upwards [(isOpen_extChartAt_source x).mem_nhds hxsource,
    he.eventually (Metric.ball_mem_nhds z hr)] with y hy hy'
  have hyb : e y ∈ Metric.ball z r := hy'
  have hh := hsame (e y) hyb
  change f (e.symm (e y)) - g (e.symm (e y)) = f (e.symm (e x)) - g (e.symm (e x)) at hh
  rwa [e.left_inv hy,e.left_inv hxsource] at hh

theorem actualSpatialGlobalPrimitive_of_local
    (D : Set M) (hD : IsOpen D) [LocallyPathConnectedSpace D] [SimplyConnectedSpace D]
    (b : D) (A : (y : M) → TangentSpace CutModel y →L[ℝ] ℝ)
    (hLocal : ∀ x ∈ D, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      ∃ f : M → ℝ, ∀ y ∈ U, HasMFDerivAt CutModel RModel f y (A y)) :
    ∃ f : M → ℝ, ∀ x ∈ D, HasMFDerivAt CutModel RModel f x (A x) := by
  classical
  choose U hU hmem hUD p hp using (fun x : D => hLocal x.val x.property)
  let C : LocalPrimitiveCover D :=
    { U := fun i => Subtype.val ⁻¹' U i
      open_U := fun i => (hU i).preimage continuous_subtype_val
      mem_U := hmem
      p := fun i y => p i y.val
      transition := by
        intro i j x hx
        have he := sameActualSpatialDifferential_germ (U i ∩ U j) ((hU i).inter (hU j))
          A (p i) (p j) (fun y hy => hp i y hy.1) (fun y hy => hp j y hy.2) x.val hx
        exact he.comp_tendsto continuous_subtype_val.continuousAt }
  obtain ⟨f,hf⟩ := C.global_germs b
  let F : M → ℝ := fun y => if hy : y ∈ D then f ⟨y,hy⟩ else 0
  refine ⟨F, ?_⟩
  intro x hx
  let a : D := ⟨x,hx⟩
  obtain ⟨c,hc⟩ := hf a a (hmem a)
  have hMap : Filter.map (Subtype.val : D → M) (𝓝 a) = 𝓝 x :=
    hD.isOpenEmbedding_subtypeVal.map_nhds_eq a
  have hG : F =ᶠ[𝓝 x] fun y => p a y + c := by
    rw [←hMap]
    change ∀ᶠ y in 𝓝 a, F y.val = p a y.val + c
    filter_upwards [hc] with y hy
    simpa [F, y.property, C] using hy
  have hshift : HasFDerivAt (fun t : ℝ => t+c) (ContinuousLinearMap.id ℝ ℝ) (p a x) :=
    (hasFDerivAt_id (𝕜:=ℝ) (p a x)).add_const c
  have hP : HasMFDerivAt CutModel RModel (fun y => p a y + c) x (A x) := by
    have hc := hshift.hasMFDerivAt.comp x (hp a x (hmem a))
    change HasMFDerivAt CutModel RModel (fun y => p a y + c) x
      ((ContinuousLinearMap.id ℝ ℝ).comp (A x)) at hc
    rwa [ContinuousLinearMap.id_comp] at hc
  exact hP.congr_of_eventuallyEq hG

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.sameActualSpatialDifferential_germ
#print axioms EMClassification.Tod3.Recovery.actualSpatialGlobalPrimitive_of_local
