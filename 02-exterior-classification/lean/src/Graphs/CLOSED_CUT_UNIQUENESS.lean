import TOD4_PHYSICAL_GERM_GLUE_R3

/-! Two actual spacelike weak graph solutions have the same
spatial differential once the previous physical flux test vanishes.
On a connected filled cut their heights differ by a single constant,
yielding actual uniqueness and exact reflection invariance. -/
namespace EMClassification.Tod4
open Set Filter
open scoped Manifold Topology
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
  [IsManifold CutModel 1 M]

theorem sameFilledCutDifferential_germ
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

theorem filledCutHeight_difference_constant
    [PreconnectedSpace M]
    (A : (y : M) → TangentSpace CutModel y →L[ℝ] ℝ)
    (f g : M → ℝ)
    (hf : ∀ y : M, HasMFDerivAt CutModel RModel f y (A y))
    (hg : ∀ y : M, HasMFDerivAt CutModel RModel g y (A y))
    (x : M) :
    ∀ y, f y-g y=f x-g x := by
  let W : Set M := {y | f y-g y=f x-g x}
  have hgerm (z : M) : (fun y => f y-g y) =ᶠ[𝓝 z] fun _ => f z-g z :=
    sameFilledCutDifferential_germ univ isOpen_univ A f g (fun y _ => hf y) (fun y _ => hg y) z (mem_univ z)
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr (fun z hz => by
    filter_upwards [hgerm z] with y hy
    exact hy.trans hz)
  have hWc : IsOpen Wᶜ := isOpen_iff_mem_nhds.mpr (fun z hz => by
    filter_upwards [hgerm z] with y hy
    intro h
    exact hz (hy.symm.trans h))
  have hCl : IsClopen W := ⟨isOpen_compl_iff.mp hWc,hW⟩
  have ha : W = univ := hCl.eq_univ ⟨x,rfl⟩
  intro y
  have hy : y ∈ W := by rw [ha]; exact mem_univ y
  exact hy

theorem filledCutHeight_uniqueness_normalized
    [PreconnectedSpace M]
    (A : (y : M) → TangentSpace CutModel y →L[ℝ] ℝ)
    (f g : M → ℝ)
    (hf : ∀ y : M, HasMFDerivAt CutModel RModel f y (A y))
    (hg : ∀ y : M, HasMFDerivAt CutModel RModel g y (A y))
    (x : M) (hx : f x=g x) :
    f=g := by
  funext y
  have H := filledCutHeight_difference_constant A f g hf hg x y
  rw [hx,sub_self] at H
  exact sub_eq_zero.mp H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.sameFilledCutDifferential_germ
#print axioms EMClassification.Tod4.filledCutHeight_difference_constant
#print axioms EMClassification.Tod4.filledCutHeight_uniqueness_normalized