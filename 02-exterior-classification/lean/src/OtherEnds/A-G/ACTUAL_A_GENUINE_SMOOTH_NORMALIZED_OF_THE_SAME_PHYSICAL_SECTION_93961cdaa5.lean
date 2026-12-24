import TOD6_OTHER_END_ACTUAL_A_TWICE_DIFFERENTIABLE_REAL_HEIGHT_AND_ITS_EXACT_AMBIENT_SET_GERM_GIVE_THE_OPEN_PRODUCT_SLAB_OF_THE_SAME_TRUE_SLICE_POINT_R2
import TOD6_OTHER_END_ACTUAL_AXIS_HIT_C2
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates
    (S:Set (Y×ℝ)) (p:Y) (z:ℝ) (d:Y×ℝ→ℝ) (dC:ContDiffAt ℝ ∞ d (p,z))
    (h:d (p,z)=0) (transverse:fderiv ℝ d (p,z) (0,1)≠0) (hr:∀ᶠ q in 𝓝 (p,z),q∈S ↔ d q=0):
    ∃B:Y→ℝ, B p=z ∧ ContDiffAt ℝ ∞ B p ∧ (∀ᶠ u in 𝓝 (p,z),u∈S ↔ u.2=B u.1):=by
  let q : Y×ℝ := (p,z)
  let c : ℝ := fderiv ℝ d q (0,1)
  have c0 : c≠0 := transverse
  let L : ℝ→L[ℝ]ℝ := c • ContinuousLinearMap.id ℝ ℝ
  let J : ℝ→L[ℝ]ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let E : ℝ≃L[ℝ]ℝ := ContinuousLinearEquiv.equivOfInverse L J
    (fun x=>by change c⁻¹*(c*x)=x;field_simp)
    (fun x=>by change c*(c⁻¹*x)=x;field_simp)
  have V : (fderiv ℝ d q).comp (ContinuousLinearMap.inr ℝ Y ℝ)=L := by
    apply ContinuousLinearMap.ext
    intro t
    change fderiv ℝ d q (0,t)=c*t
    rw [show ((0,t):Y×ℝ)= t • ((0,1):Y×ℝ) by simp,map_smul,smul_eq_mul]
    exact mul_comm _ _
  have inv : ((fderiv ℝ d q).comp (ContinuousLinearMap.inr ℝ Y ℝ)).IsInvertible := by
    rw [V]
    exact ⟨E,rfl⟩
  have reg : ContDiffAt ℝ ∞ d q := dC
  let B := reg.implicitFunction (by simp) inv
  have BC : ContDiffAt ℝ ∞ B p := reg.contDiffAt_implicitFunction _ _
  have eq : ∀ᶠ w in 𝓝 q,d w=d q ↔ B w.1=w.2 :=
    reg.eventually_apply_eq_iff_implicitFunction _ _
  have at0:(d q=d q ↔ B q.1=q.2):=eq.self_of_nhds
  refine ⟨B,at0.mp rfl,BC,?_⟩
  filter_upwards [hr,eq] with w hw hEq
  have hz : d q=0:=h
  rw [hz] at hEq
  exact hw.trans (hEq.trans eq_comm)
end
end EMClassification
#print axioms EMClassification.a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates
