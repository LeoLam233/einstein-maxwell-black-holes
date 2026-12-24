import C30RSeatSpin.OriginalPhysicalEveryComplementaryFaceOfTheSameFiniteAngularContoursLiesInOneGenuinePlanarRoomR2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! In a genuine chart circle, one of the two Cartesian angle differences
is nonzero. Its original sign selects a smooth radial inverse on that
side. The first new column is the exact old squared radius minus the
chosen radius squared; on the old contour it is zero. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000

local notation "E" => OriginalNativeAnglePlane

private def actualAngularRadialTargetValue (c : E) (r : ℝ) (w : E) : ℝ :=
  r^2+w.1-(w.2-c.2)^2

private def actualAngularSignedOneAxisNativeRoom (c : E) (r σ : ℝ) (ha : σ*σ=1) :
    OpenPartialHomeomorph E E := by
  let f (y : E) := (originalAngularDiscRadiusSq c y-r^2,y.2)
  let g (w : E) := (c.1+σ*Real.sqrt (actualAngularRadialTargetValue c r w),w.2)
  let U := {y : E | 0<σ*(y.1-c.1)}
  let V := {w : E | 0<actualAngularRadialTargetValue c r w}
  have newReads (y : E) : actualAngularRadialTargetValue c r (f y)=(y.1-c.1)^2 := by
    unfold f actualAngularRadialTargetValue originalAngularDiscRadiusSq
    dsimp only
    ring
  have signInv (w : E) : (g w).1-c.1=σ*Real.sqrt (actualAngularRadialTargetValue c r w) := by
    unfold g
    simp
  have fC : Continuous f := by unfold f originalAngularDiscRadiusSq; fun_prop
  have gC : Continuous g := by unfold g actualAngularRadialTargetValue; fun_prop
  have Uo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have Vo : IsOpen V := isOpen_lt continuous_const (by unfold actualAngularRadialTargetValue; fun_prop)
  refine
    { toFun := f, invFun := g, source := U, target := V,
      map_source' := ?_, map_target' := ?_, left_inv' := ?_, right_inv' := ?_,
      open_source := Uo, open_target := Vo, continuousOn_toFun := fC.continuousOn,
      continuousOn_invFun := gC.continuousOn }
  · intro y hy
    change 0<σ*(y.1-c.1) at hy
    change 0<actualAngularRadialTargetValue c r (f y)
    rw [newReads]
    refine sq_pos_of_ne_zero ?_
    intro z
    rw [z,mul_zero] at hy
    exact lt_irrefl 0 hy
  · intro w hw
    change 0<actualAngularRadialTargetValue c r w at hw
    change 0<σ*((g w).1-c.1)
    rw [signInv,←mul_assoc,ha,one_mul]
    exact Real.sqrt_pos.2 hw
  · intro y hy
    change 0<σ*(y.1-c.1) at hy
    have rs : (σ*(y.1-c.1))^2=(y.1-c.1)^2 := by rw [mul_pow,pow_two σ,ha,one_mul]
    have root : Real.sqrt ((y.1-c.1)^2)=σ*(y.1-c.1) := by
      rw [←rs,Real.sqrt_sq hy.le]
    apply Prod.ext
    · change c.1+σ*Real.sqrt (actualAngularRadialTargetValue c r (f y))=y.1
      rw [newReads,root,←mul_assoc,ha,one_mul]
      ring
    · rfl
  · intro w hw
    change 0<actualAngularRadialTargetValue c r w at hw
    apply Prod.ext
    · change originalAngularDiscRadiusSq c (g w)-r^2=w.1
      unfold originalAngularDiscRadiusSq
      rw [signInv,mul_pow,pow_two σ,ha,one_mul,Real.sq_sqrt hw.le]
      change (r^2+w.1-(w.2-c.2)^2)+(w.2-c.2)^2-r^2=w.1
      ring
    · rfl

theorem one_actual_angular_circle_has_a_signed_squared_radius_coordinate_in_its_own_native_open_room
    {X : Type*} [TopologicalSpace X] (D : ActualOriginalNativeAngularDiscSeed X)
    {r : ℝ} (r₀ : 0<r) (rh : r≤D.limit) (x : X) (hx : x∈D.actualContour r) :
    ∃ e : OpenPartialHomeomorph E E,
      D.chart x∈e.source ∧ (e (D.chart x)).1=0 ∧ e.source⊆D.chart.target ∧
      ∀y,(e y).1=originalAngularDiscRadiusSq (D.chart D.center) y-r^2 := by
  let c := D.chart D.center
  let y := D.chart x
  have marked := (D.the_actual_native_contour_is_exactly_the_original_chart_radial_level r₀ rh).le hx
  have yin : y∈D.chart.target := D.chart.map_source marked.1
  have radial : originalAngularDiscRadiusSq c y=r^2 := marked.2
  have atLeast : y.1≠c.1 ∨ y.2≠c.2 := by
    by_contra! no
    simp [originalAngularDiscRadiusSq,no.1,no.2] at radial
    exact (sq_pos_of_pos r₀).ne' radial.symm
  have chooseSign (m : ℝ) (ne : m≠0) : ∃ σ : ℝ,σ*σ=1 ∧ 0<σ*m := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨-1,by norm_num,by simpa using (neg_pos.mpr h)⟩
    · exact ⟨1,by norm_num,by simpa using h⟩
  have common (k : OpenPartialHomeomorph E E)
      (yes : y∈k.source)
      (read : ∀z,(k z).1=originalAngularDiscRadiusSq c z-r^2) : ∃ e : OpenPartialHomeomorph E E,
      D.chart x∈e.source ∧ (e (D.chart x)).1=0 ∧ e.source⊆D.chart.target ∧
      ∀z,(e z).1=originalAngularDiscRadiusSq c z-r^2 := by
    let e := k.restr D.chart.target
    have eq : e.source=k.source∩D.chart.target := k.restr_source' _ D.chart.open_target
    refine ⟨e,?_ ,?_ ,?_ ,read⟩
    · change y∈e.source
      rw [eq]
      exact ⟨yes,yin⟩
    · change (k y).1=0
      rw [read,radial,sub_self]
    · rw [eq]
      exact inter_subset_right
  rcases atLeast with l|l
  · obtain ⟨σ,unit,sign⟩ := chooseSign (y.1-c.1) (sub_ne_zero.mpr l)
    let k := actualAngularSignedOneAxisNativeRoom c r σ unit
    exact common k sign (fun _=>rfl)
  · obtain ⟨σ,unit,sign⟩ := chooseSign (y.2-c.2) (sub_ne_zero.mpr l)
    let swap := (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph
    let k := actualAngularSignedOneAxisNativeRoom (c.2,c.1) r σ unit
    let e := swap.trans k
    refine common e ?_ ?_
    · exact ⟨mem_univ _,sign⟩
    · intro z
      change (z.2-c.2)^2+(z.1-c.1)^2-r^2=originalAngularDiscRadiusSq c z-r^2
      unfold originalAngularDiscRadiusSq
      ring

#print axioms one_actual_angular_circle_has_a_signed_squared_radius_coordinate_in_its_own_native_open_room
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

