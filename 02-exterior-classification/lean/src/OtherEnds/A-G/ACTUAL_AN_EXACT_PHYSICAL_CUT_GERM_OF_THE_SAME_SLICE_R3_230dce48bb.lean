import TOD6_OTHER_END_ACTUAL_A_TWICE_DIFFERENTIABLE_REAL_HEIGHT_AND_ITS_EXACT_AMBIENT_SET_GERM_GIVE_THE_OPEN_PRODUCT_SLAB_OF_THE_SAME_TRUE_SLICE_POINT_R2
import TOD6_OTHER_END_ACTUAL_AXIS_HIT_C2
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem actual_original_scalar_null_transversality_constructs_the_twice_differentiable_height_germ_of_the_exact_physical_slice
    (S:Set (Y×ℝ)) (p:Y) (z:ℝ) (d:Y×ℝ→ℝ) (dC:ContDiffAt ℝ (1+1) d (p,z))
    (h:d (p,z)=0) (transverse:fderiv ℝ d (p,z) (0,1)≠0) (hr:∀ᶠ q in 𝓝 (p,z),q∈S ↔ d q=0):
    Nonempty (HorizonActualSliceHeightGerm S (p,z)):=by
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
  have reg : ContDiffAt ℝ (1+1) d q := dC
  let B := reg.implicitFunction (by decide) inv
  have BC : ContDiffAt ℝ (1+1) B p := reg.contDiffAt_implicitFunction _ _
  have eq : ∀ᶠ w in 𝓝 q,d w=d q ↔ B w.1=w.2 :=
    reg.eventually_apply_eq_iff_implicitFunction _ _
  apply actual_exact_height_read_in_one_ambient_neighborhood_of_a_genuine_slice_point_yields_the_C2_open_product_slab S (p,z) B BC
  filter_upwards [hr,eq] with w hw hEq
  have hz : d q=0:=h
  rw [hz] at hEq
  exact hw.trans (hEq.trans eq_comm)
end
end EMClassification
#print axioms EMClassification.actual_original_scalar_null_transversality_constructs_the_twice_differentiable_height_germ_of_the_exact_physical_slice
