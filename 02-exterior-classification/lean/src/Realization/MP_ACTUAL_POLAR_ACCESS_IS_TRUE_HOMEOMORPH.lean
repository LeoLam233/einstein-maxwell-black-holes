import TOD2_REALIZATION_MP_ACTUAL_EXTERIOR_JET_REGULARITY
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_PRODUCT_COMPACT_CLOCK_SLAB_R2

/-! The actual positive radial blow-up and its inverse give the
native punctured spatial chart. This is the same Euclidean radius
used in the MP harmonic field, not the auxiliary sup norm. -/
namespace EMClassification.MPCenters
open Set Function KNConverse
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000

theorem mp_actual_physical_center_radius_continuous (c:Spatial) :
    Continuous (mpActualAmbientRadius c) := by
  have H (i:Ix3) : Continuous (fun x:Spatial=>x i-c i) :=
    (continuous_apply i).sub continuous_const
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _=>(H i).mul (H i)))

theorem mp_actual_Euclidean_radius_of_true_positive_radial_blowup
    (c:Spatial) (r:ℝ) (hr:0≤r) (n:KNUnitDirection) :
    mpActualAmbientRadius c (c+r • n.val)=r := by
  have Q : spatialDot (r • n.val) (r • n.val)=r^2*spatialDot n.val n.val := by
    unfold spatialDot
    simp only [Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
    ring
  have N:spatialDot n.val n.val=1:=n.property
  unfold mpActualAmbientRadius
  have D : (c+r • n.val)-c=r • n.val := by abel
  rw [D,Q,N,mul_one,Real.sqrt_sq hr]

def mpActualSamePuncturedDirection (c:Spatial) (x:{x:Spatial // x≠c}) : KNUnitDirection := by
  let r:=mpActualAmbientRadius c x.val
  have R:0<r:=(norm_MP_actual_ambient_radius_smooth_away c x.val x.property).2
  refine ⟨r⁻¹ • (x.val-c),?_⟩
  have A : spatialDot (x.val-c) (x.val-c)=r^2 := by
    change spatialDot (x.val-c) (x.val-c)=(Real.sqrt (spatialDot (x.val-c) (x.val-c)))^2
    exact (Real.sq_sqrt (by unfold spatialDot; exact Finset.sum_nonneg (fun i _=>mul_self_nonneg _))).symm
  have B : spatialDot (r⁻¹ • (x.val-c)) (r⁻¹ • (x.val-c))=
      (r⁻¹)^2*spatialDot (x.val-c) (x.val-c) := by
    unfold spatialDot
    simp only [Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
    ring
  rw [B,A,←mul_pow,inv_mul_cancel₀ R.ne',one_pow]

def mpActualPhysicalPolarHomeomorph (c:Spatial) :
    (Ioi (0:ℝ))×KNUnitDirection ≃ₜ {x:Spatial // x≠c} where
  toFun a := ⟨c+a.1.val • a.2.val,by
    intro E
    have H:=mp_actual_Euclidean_radius_of_true_positive_radial_blowup c a.1.val a.1.property.le a.2
    rw [E,show mpActualAmbientRadius c c=0 by simp [mpActualAmbientRadius,spatialDot]] at H
    exact a.1.property.ne' H.symm⟩
  invFun x := (⟨mpActualAmbientRadius c x.val,
    (norm_MP_actual_ambient_radius_smooth_away c x.val x.property).2⟩,mpActualSamePuncturedDirection c x)
  left_inv a := by
    have A := mp_actual_Euclidean_radius_of_true_positive_radial_blowup c a.1.val a.1.property.le a.2
    apply Prod.ext (Subtype.ext A)
    apply Subtype.ext
    change ((mpActualAmbientRadius c (c+a.1.val • a.2.val))⁻¹ • ((c+a.1.val • a.2.val)-c))=a.2.val
    rw [A,show (c+a.1.val • a.2.val)-c=a.1.val • a.2.val by abel,smul_smul,
      inv_mul_cancel₀ a.1.property.ne',one_smul]
  right_inv x := by
    apply Subtype.ext
    let r:=mpActualAmbientRadius c x.val
    have a : r≠0:=(norm_MP_actual_ambient_radius_smooth_away c x.val x.property).2.ne'
    change c+r • (r⁻¹ • (x.val-c))=x.val
    rw [smul_smul,mul_inv_cancel₀ a,one_smul]
    abel
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have R : Continuous (fun x:{x:Spatial // x≠c}=>mpActualAmbientRadius c x.val) :=
      (mp_actual_physical_center_radius_continuous c).comp continuous_subtype_val
    apply (R.subtype_mk _).prodMk
    apply Continuous.subtype_mk
    exact (R.inv₀ (fun x=>(norm_MP_actual_ambient_radius_smooth_away c x.val x.property).2.ne')).smul
      (continuous_subtype_val.sub continuous_const)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_Euclidean_radius_of_true_positive_radial_blowup
#print axioms EMClassification.MPCenters.mpActualPhysicalPolarHomeomorph
