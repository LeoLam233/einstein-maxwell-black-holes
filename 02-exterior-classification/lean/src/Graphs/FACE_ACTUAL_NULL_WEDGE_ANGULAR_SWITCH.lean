import TOD4_GRAPH_FACE_ACTUAL_ANGULAR_HOMOGENEITY_R4

/-! The normal-exponential eigenchart supplied by the original
return map uses A=X¹+X⁰, B=X¹−X⁰. This degree-zero angular
switch is literally one on its positive closed exterior quadrant,
not just an equality on a tube about the graph. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFaceNullAngularRead (x : SpaceTimeModel) : ℝ :=
  2*(x 0+x 1)/actualGraphNormalRadius x

def actualFaceNullAngularSwitch (x : SpaceTimeModel) : ℝ :=
  (1+Real.smoothTransition (actualFaceNullAngularRead x)-
    Real.smoothTransition (-actualFaceNullAngularRead x))/2

theorem actualFaceNullAngularSwitch_flip (x : SpaceTimeModel) :
    actualFaceNullAngularSwitch (actualGraphSpacetimeFaceReflect x)=1-actualFaceNullAngularSwitch x := by
  have R : actualFaceNullAngularRead (actualGraphSpacetimeFaceReflect x)= -actualFaceNullAngularRead x := by
    unfold actualFaceNullAngularRead actualGraphNormalRadius
    rw [actualGraphSpacetimeFaceReflect_x0,actualGraphSpacetimeFaceReflect_x1,neg_sq,neg_sq]
    ring
  unfold actualFaceNullAngularSwitch
  rw [R,neg_neg]
  ring

theorem actualFaceNullAngularSwitch_outer_one (x : SpaceTimeModel)
    (a : 0≤x 0) (b : 0≤x 1) (r : 0<actualGraphNormalRadius x) :
    actualFaceNullAngularSwitch x=1 := by
  have q : (actualGraphNormalRadius x)^2=(x 0)^2+(x 1)^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have e : actualGraphNormalRadius x≤x 0+x 1 := by
    apply (sq_le_sq₀ r.le (add_nonneg a b)).mp
    rw [q]
    nlinarith only [mul_nonneg a b]
  have p : 1≤actualFaceNullAngularRead x := by
    unfold actualFaceNullAngularRead
    exact (le_div_iff₀ r).mpr (by nlinarith only [e,a,b])
  unfold actualFaceNullAngularSwitch
  rw [Real.smoothTransition.one_of_one_le p,Real.smoothTransition.zero_of_nonpos (by linarith only [p])]
  norm_num

theorem actualFaceNullAngularSwitch_projection (x : SpaceTimeModel) :
    actualFaceNullAngularSwitch (actualFaceNormalProjection x)=actualFaceNullAngularSwitch x := by
  unfold actualFaceNullAngularSwitch actualFaceNullAngularRead
  simp [actualFaceNormalRadius_projection,actualFaceNormalProjection_read]

theorem actualFaceNullAngularSwitch_scale (r : ℝ) (h : 0<r) (x : SpaceTimeModel) :
    actualFaceNullAngularSwitch (r • x)=actualFaceNullAngularSwitch x := by
  have e : actualFaceNullAngularRead (r • x)=actualFaceNullAngularRead x := by
    unfold actualFaceNullAngularRead
    rw [actualFaceNormalRadius_smul r h.le]
    change 2*(r*x 0+r*x 1)/(r*actualGraphNormalRadius x)=2*(x 0+x 1)/actualGraphNormalRadius x
    rw [show 2*(r*x 0+r*x 1)=r*(2*(x 0+x 1)) by ring,mul_div_mul_left _ _ h.ne']
  unfold actualFaceNullAngularSwitch
  rw [e]

theorem actualFaceNullAngularSwitch_smoothOn_positive :
    ContDiffOn ℝ ∞ actualFaceNullAngularSwitch actualFacePositiveNormalSet := by
  intro x hx
  have rp : 0<actualGraphNormalRadius x := hx
  let v₀ : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) 0
  let v₁ : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) 1
  have P : ContDiff ℝ ∞ (fun y=>v₀ y^2+v₁ y^2) := (v₀.contDiff.pow 2).add (v₁.contDiff.pow 2)
  have p₀ : 0<v₀ x^2+v₁ x^2 := Real.sqrt_pos.mp rp
  have R : ContDiffAt ℝ ∞ actualGraphNormalRadius x := P.contDiffAt.sqrt p₀.ne'
  have B : ContDiffAt ℝ ∞ actualFaceNullAngularRead x :=
    (contDiffAt_const.mul ((v₀.contDiff.add v₁.contDiff).contDiffAt)).div R rp.ne'
  unfold actualFaceNullAngularSwitch
  exact (((contDiffAt_const.add (Real.smoothTransition.contDiff.contDiffAt.comp x B)).sub
    (Real.smoothTransition.contDiff.contDiffAt.comp x B.neg)).div_const 2).contDiffWithinAt

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFaceNullAngularSwitch_outer_one
#print axioms EMClassification.Tod4.actualFaceNullAngularSwitch_flip
#print axioms EMClassification.Tod4.actualFaceNullAngularSwitch_smoothOn_positive
