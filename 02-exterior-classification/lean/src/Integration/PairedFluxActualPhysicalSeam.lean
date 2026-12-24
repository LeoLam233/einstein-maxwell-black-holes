import integration_tod3.PairedFluxActualCompactCollarLedger
import integration_tod3.PairedFluxActualNativeBookDensity
import integration_tod3.SpinActualQuaternionRelativeSign

/-! C30R L4806 and L4943. The scalar switch genuinely kills the
compact-face flux, and the spin flux is the same physical observable
on a seam with opposite outward normals. No hidden boundary term is
added to the compact partition. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_paired_switch_compact_native_face_normal_zero
    (h : SpatialCov2) (v w t : SpaceModel→ℝ) (E Z : SpaceModel→Tangent)
    (s : ℝ) (q : ℝ×ℝ)
    (vv : v (actualSpaceCubeCL.symm (q,s))=w (actualSpaceCubeCL.symm (q,s)))
    (t0 : t (actualSpaceCubeCL.symm (q,s))=0)
    (tang : let x := actualSpaceCubeCL.symm (q,s)
      nativeSpinMetricPair (h x) (Z x) (nativeSpinFaceNormal (h x))=0) :
    actualNativeSpinCollarFace h
      (actualNativeSwitchVector (actualPairedSwitchA v w) (actualPairedSwitchB v w t)
        (fun y=>(2:ℝ) • E y) (fun y=>-(actualPairedSwitchW v w y) • Z y)) s q=0 := by
  let x := actualSpaceCubeCL.symm (q,s)
  let n := nativeSpinFaceNormal (h x)
  let W := actualPairedSwitchW v w
  have F : actualNativeSwitchVector (actualPairedSwitchA v w) (actualPairedSwitchB v w t)
      (fun y=>(2:ℝ) • E y) (fun y=>-(W y) • Z y) x=-(W x) • Z x := by
    change max (v x^2-w x^2) (t x*W x) • ((2:ℝ) • E x)+(-(W x) • Z x)=_
    rw [show v x=w x from vv,show t x=0 from t0,sub_self,zero_mul,max_self,zero_smul,zero_add]
  unfold actualNativeSpinCollarFace
  change nativeSpinFaceMetricArea (h x)*nativeSpinMetricPair (h x) _ n = 0
  rw [F]
  have e : nativeSpinMetricPair (h x) (-(W x) • Z x) n=
      -(W x)*nativeSpinMetricPair (h x) (Z x) n := by
    unfold nativeSpinMetricPair
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [e,show nativeSpinMetricPair (h x) (Z x) n=0 from tang,mul_zero,mul_zero]

theorem actual_real_spin_pair_same_under_unit_transition
    (s : NativeSpinQuaternion) (hs : nativeSpinQNorm s=1) (z w : Spin) :
    hRe (nativeSpinQAction s z) (nativeSpinQAction s w)=hRe z w := by
  have I (p q : Spin) :
      2*hRe p q=sqSpin (p+q)-sqSpin p-sqSpin q := by spin_components
  have A : nativeSpinQAction s (z+w)=nativeSpinQAction s z+nativeSpinQAction s w := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp only [nativeSpinQAction] <;> spin_components
  have E := I (nativeSpinQAction s z) (nativeSpinQAction s w)
  rw [←A,actual_c30r_spin_quaternion_norm,actual_c30r_spin_quaternion_norm,actual_c30r_spin_quaternion_norm,
    hs,one_mul,one_mul,one_mul] at E
  linarith only [E,I z w]

theorem actual_spin_Dirac_normal_takes_same_value_in_rotated_frame
    (s : NativeSpinQuaternion) (hs : nativeSpinQNorm s=1)
    (z d : Spin) (ν : Tangent) :
    hRe (clV (nativeSpinQRotate s ν) (nativeSpinQAction s d)) (nativeSpinQAction s z)=
      hRe (clV ν d) z := by
  rw [←actual_c30r_spin_quaternion_rotation_intertwines,
    (actual_c30r_spin_quaternion_inverse_action s hs d).2,
    actual_real_spin_pair_same_under_unit_transition s hs]

theorem actual_spin_same_seam_opposite_normal_terms_cancel
    (s : NativeSpinQuaternion) (hs : nativeSpinQNorm s=1)
    (z d : Spin) (ν : Tangent) (a area dn : ℝ) :
    area*a*(dn+2*hRe (clV ν d) z)+
      area*a*((-dn)+2*hRe (clV (-(nativeSpinQRotate s ν)) (nativeSpinQAction s d)) (nativeSpinQAction s z))=0 := by
  have M : ∀ (v : Tangent) (q w : Spin),hRe (clV (-v) q) w= -hRe (clV v q) w := by
    intro v q w
    spin_components
  rw [M,actual_spin_Dirac_normal_takes_same_value_in_rotated_frame s hs]
  ring

#print axioms actual_paired_switch_compact_native_face_normal_zero
#print axioms actual_real_spin_pair_same_under_unit_transition
#print axioms actual_spin_same_seam_opposite_normal_terms_cancel
end
end EMClassification.Tod3.SwitchedFlux
