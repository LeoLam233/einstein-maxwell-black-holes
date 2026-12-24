import TOD4_GRAPH_FACE_ACTUAL_DIAGONAL_AXIS_JETS_R2

/-! The physical switch lives on the real two-dimensional normal
plane. Its true normal radius is exactly the Euclidean projection
norm; the switch has degree zero and all tangent derivatives vanish. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFaceAmbientAxis (i : Ix4) : SpaceTimeModel := (EuclideanSpace.basisFun Ix4 ℝ) i

theorem actualFaceAmbientAxis_read (i j : Ix4) :
    actualFaceAmbientAxis i j=if j=i then 1 else 0 := by
  simp [actualFaceAmbientAxis,EuclideanSpace.basisFun_apply ]

def actualFaceNormalProjection : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  (PiLp.proj 2 (fun _ : Ix4=>ℝ) 0).smulRight (actualFaceAmbientAxis 0)+
    (PiLp.proj 2 (fun _ : Ix4=>ℝ) 1).smulRight (actualFaceAmbientAxis 1)

theorem actualFaceNormalProjection_read (x : SpaceTimeModel) (i : Ix4) :
    actualFaceNormalProjection x i=if i=0 ∨ i=1 then x i else 0 := by
  change x 0*actualFaceAmbientAxis 0 i+x 1*actualFaceAmbientAxis 1 i=_
  rw [actualFaceAmbientAxis_read,actualFaceAmbientAxis_read]
  fin_cases i <;> simp

theorem actualFaceNormalProjection_axis (i : Ix4) :
    actualFaceNormalProjection (actualFaceAmbientAxis i)=(if i=0 ∨ i=1 then (1:ℝ) else 0) • actualFaceAmbientAxis i := by
  apply PiLp.ext
  intro j
  rw [actualFaceNormalProjection_read]
  change _ = (if i=0 ∨ i=1 then (1:ℝ) else 0)*actualFaceAmbientAxis i j
  rw [actualFaceAmbientAxis_read]
  by_cases h : j=i
  · subst j
    simp
  · simp [h]

theorem actualFaceNormalProjection_norm (x : SpaceTimeModel) :
    ‖actualFaceNormalProjection x‖=actualGraphNormalRadius x := by
  have H := PiLp.norm_sq_eq_of_L2 (fun _ : Ix4=>ℝ) (actualFaceNormalProjection x)
  have A : ‖actualFaceNormalProjection x‖^2=(x 0)^2+(x 1)^2 := by
    simpa [Fin.sum_univ_four,actualFaceNormalProjection_read,Real.norm_eq_abs,sq_abs] using H
  unfold actualGraphNormalRadius
  rw [←A,Real.sqrt_sq (norm_nonneg _)]

theorem actualFaceNormalRadius_projection (x : SpaceTimeModel) :
    actualGraphNormalRadius (actualFaceNormalProjection x)=actualGraphNormalRadius x := by
  unfold actualGraphNormalRadius
  simp only [actualFaceNormalProjection_read]
  norm_num

theorem actualFaceNormalRadius_smul (r : ℝ) (h : 0≤r) (x : SpaceTimeModel) :
    actualGraphNormalRadius (r • x)=r*actualGraphNormalRadius x := by
  rw [←actualFaceNormalProjection_norm,←actualFaceNormalProjection_norm,map_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg h]

theorem actualFaceNormalRadius_continuous : Continuous actualGraphNormalRadius :=
  actualFaceNormalProjection.continuous.norm.congr actualFaceNormalProjection_norm

theorem actualFaceAngular_projection (x : SpaceTimeModel) :
    actualGraphFaceAngularSwitch (actualFaceNormalProjection x)=actualGraphFaceAngularSwitch x := by
  unfold actualGraphFaceAngularSwitch actualGraphFaceAngularRead
  rw [actualFaceNormalRadius_projection,actualFaceNormalProjection_read]
  simp

theorem actualFaceAngular_scale (r : ℝ) (h : 0<r) (x : SpaceTimeModel) :
    actualGraphFaceAngularSwitch (r • x)=actualGraphFaceAngularSwitch x := by
  have e : actualGraphFaceAngularRead (r • x)=actualGraphFaceAngularRead x := by
    unfold actualGraphFaceAngularRead
    rw [actualFaceNormalRadius_smul r h.le]
    change 2*(r*x 1)/(r*actualGraphNormalRadius x)=2*x 1/actualGraphNormalRadius x
    rw [show 2*(r*x 1)=r*(2*x 1) by ring,mul_div_mul_left _ _ h.ne']
  unfold actualGraphFaceAngularSwitch
  rw [e]

def actualFacePositiveNormalSet : Opens SpaceTimeModel :=
  ⟨{x | 0<actualGraphNormalRadius x},isOpen_lt continuous_const actualFaceNormalRadius_continuous⟩

theorem actualFaceAngular_smoothOn_positive :
    ContDiffOn ℝ ∞ actualGraphFaceAngularSwitch actualFacePositiveNormalSet :=
  fun x hx=>(actualGraphFaceAngular_switch_smooth_off_normal_axis x hx).contDiffWithinAt

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFaceNormalProjection_norm
#print axioms EMClassification.Tod4.actualFaceAngular_projection
#print axioms EMClassification.Tod4.actualFaceAngular_scale
#print axioms EMClassification.Tod4.actualFaceAngular_smoothOn_positive
