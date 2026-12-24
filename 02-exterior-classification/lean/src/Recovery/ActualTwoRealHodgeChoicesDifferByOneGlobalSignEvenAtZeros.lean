import TOD2_NORM_ACTUAL_TAIL_CONNECTED_ORIENTATION
import TOD4_HODGE_ORIENTATION_R4
import TOD2_REALIZATION_ACTUAL_WRITTEN_PHYSICAL_PULL_BY_NATIVE_COLUMNS_R2
import integration_tod3.RestActualOriginalTruncatedSpinCore

/-! Compare actual Hodge duals, not signs inferred from a nonzero
electromagnetic component. The relative sign of two registered physical
orientations is invariant under every native chart change and locally
constant on the original connected DOC, even at every zero of F. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 ConverseGlue ChartCovariance RestHarmonic
open scoped Manifold Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

omit [IsManifold STModel ∞ M] in
theorem actual_recovery_all_real_orientations_have_one_relative_sign
    (D:Set M) (dop:IsOpen D) (dc:IsPreconnected D) (b:M) (hb:b∈D) (a c:ActualOrientationOn D) :
    ∃s:ℝ,(s=1 ∨ s= -1) ∧ ∀p y:M,y∈D→y∈(extChartAt STModel p).source→
      c.sign p (extChartAt STModel p y)=s*a.sign p (extChartAt STModel p y) := by
  let f:=fun y:M=>c.sign y (extChartAt STModel y y)*a.sign y (extChartAt STModel y y)
  have unit (o:ActualOrientationOn D) (p y:M) (h:y∈D) (hy:y∈(extChartAt STModel p).source) :
      o.sign p (extChartAt STModel p y)=1 ∨ o.sign p (extChartAt STModel p y)= -1 :=
    o.sign_unit p _ ((extChartAt STModel p).map_source hy) (((extChartAt STModel p).left_inv hy).symm ▸ h)
  have native (p y:M) (h:y∈D) (hy:y∈(extChartAt STModel p).source) :
      c.sign p (extChartAt STModel p y)*a.sign p (extChartAt STModel p y)=f y := by
    have yy:=mem_extChartAt_source (I:=STModel) y
    have ta:=a.transitions p y y h hy yy
    have tc:=c.transitions p y y h hy yy
    unfold f
    rcases unit a p y h hy with a₁|a₁ <;> rcases unit a y y h yy with a₂|a₂ <;>
      rcases unit c p y h hy with c₁|c₁ <;> rcases unit c y y h yy with c₂|c₂ <;>
      rw [a₁,c₁] <;> rw [a₂,c₂] <;> rw [a₁,a₂] at ta <;> rw [c₁,c₂] at tc <;> norm_num at * <;> linarith
  have fu (y:M) (hy:y∈D) : f y=1 ∨ f y= -1 := by
    unfold f
    rcases unit a y y hy (mem_extChartAt_source _) with h|h <;>
      rcases unit c y y hy (mem_extChartAt_source _) with j|j <;> rw [h,j] <;> norm_num
  have loc (y:M) (hy:y∈D) : ∀ᶠ z in 𝓝 y,f z=f y := by
    let e:=extChartAt STModel y
    have src:y∈e.source:=mem_extChartAt_source _
    have ec:ContinuousAt (e:M→SpaceTimeModel) y:=(continuousOn_extChartAt y).continuousAt ((isOpen_extChartAt_source y).mem_nhds src)
    have ar:=(orientationSign_germ dop a y (e y) (e.map_source src) ((e.left_inv src).symm ▸ hy)).comp_tendsto ec
    have cr:=(orientationSign_germ dop c y (e y) (e.map_source src) ((e.left_inv src).symm ▸ hy)).comp_tendsto ec
    filter_upwards [dop.mem_nhds hy,(isOpen_extChartAt_source y).mem_nhds src,ar,cr] with z hz zs az cz
    rw [←native y z hz zs]
    change c.sign y (e z)*a.sign y (e z)=c.sign y (e y)*a.sign y (e y)
    rw [show a.sign y (e z)=a.sign y (e y) from az,show c.sign y (e z)=c.sign y (e y) from cz]
  have one:=norm_actual_orientation_one_sign_on_connected_domain dop dc f fu loc hb
  refine ⟨f b,fu b hb,?_⟩
  intro p y yD ys
  have r:=(native p y yD ys).trans (one y yD)
  rw [←r]
  rcases unit a p y yD ys with a'|a' <;> rw [a'] <;> ring

theorem actual_recovery_any_two_duals_of_same_physical_field_differ_only_by_one_global_sign
    (D:Set M) (dop:IsOpen D) (dc:IsPreconnected D) (b:M) (hb:b∈D)
    (g E U V:MetricField M) (u:ActualDualOn D g E U) (v:ActualDualOn D g E V) :
    ∃s:ℝ,(s=1 ∨ s= -1) ∧ ∀x∈D,∀a b:TVec x,V x a b=s*U x a b := by
  obtain ⟨p,hp⟩:=u
  obtain ⟨q,hq⟩:=v
  obtain ⟨s,su,rel⟩:=actual_recovery_all_real_orientations_have_one_relative_sign D dop dc b hb p q
  refine ⟨s,su,?_⟩
  intro x hx a b
  let e:=extChartAt STModel x
  let z:=e x
  have xs:x∈e.source:=mem_extChartAt_source _
  have tz:z∈e.target:=e.map_source xs
  have dz:e.symm z∈D := (e.left_inv xs).symm ▸ hx
  have coeff (i j:Ix4) : coordTensor V x z i j=s*coordTensor U x z i j := by
    rw [hq x z tz dz i j,hp x z tz dz i j,rel x x hx xs,mul_assoc]
  let a':=chartForward x x a
  let b':=chartForward x x b
  have eq : chartB (coordTensor V x) z a' b'=s*chartB (coordTensor U x) z a' b' := by
    simp only [chartB_eval,coeff,Finset.mul_sum,mul_assoc]
  rw [actual_coordTensor_bilinear_uses_exact_backward_tangents V x x xs a' b',
      actual_coordTensor_bilinear_uses_exact_backward_tangents U x x xs a' b'] at eq
  simpa only [a',b',chartBackward_forward x x xs] using eq

#print axioms actual_recovery_all_real_orientations_have_one_relative_sign
#print axioms actual_recovery_any_two_duals_of_same_physical_field_differ_only_by_one_global_sign
end
end EMClassification.Tod3.Recovery