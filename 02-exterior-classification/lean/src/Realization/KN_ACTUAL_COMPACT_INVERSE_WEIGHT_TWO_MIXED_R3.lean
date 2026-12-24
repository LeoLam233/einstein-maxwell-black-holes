
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_INVERSE_ADM_FAR_ROOM_R3

/-! The compact inverse time/space row has an exact second weight,
not only a small value. This is the original shift contribution to
the second fundamental form of the physical far cut. -/
namespace EMClassification.KNConverse
open Set Function Matrix ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1910000

def knActualCompactMixedInverseProfile (P:Parameters) (z:ℝ×SpaceModel) (j:Ix3) : ℝ :=
  -((knActualCompactPhysicalMatrix P z)⁻¹) 0 0*
    ∑ i:Ix3,knActualShiftedCompactMixedQuadratic P z.1 (WithLp.ofLp z.2) i *
      ((knActualCompactPhysicalSpatialBlock P z)⁻¹) i j

def knActualCompactClockLapse (P:Parameters) (z:ℝ×SpaceModel) : ℝ :=
  (Real.sqrt (-((knActualCompactPhysicalMatrix P z)⁻¹) 0 0))⁻¹

theorem kn_actual_same_compact_inverse_mixed_row_factors
    (P:Parameters) (z:ℝ×SpaceModel) (Z:z∈knActualCompactNonsingularRoom P) (j:Ix3) :
    ((knActualCompactPhysicalMatrix P z)⁻¹) 0 j.succ=z.1^2*knActualCompactMixedInverseProfile P z j := by
  let G:=knActualCompactPhysicalMatrix P z
  let W:=knActualCompactPhysicalSpatialBlock P z
  let B:=fun i:Ix3=>knActualShiftedCompactMixedQuadratic P z.1 (WithLp.ofLp z.2) i
  let J : Matrix (Fin 1) Ix3 ℝ:=fun _ i=>G⁻¹ 0 i.succ
  let R : Matrix (Fin 1) Ix3 ℝ:=fun _ i=> -(G⁻¹ 0 0)*z.1^2*B i
  have D:IsUnit G.det:=isUnit_iff_ne_zero.mpr Z.2.1
  have H:IsUnit W.det:=isUnit_iff_ne_zero.mpr Z.2.2
  have E:J*W=R:=by
    ext a i
    have h:=congrArg (fun T:Matrix Ix4 Ix4 ℝ=>T 0 i.succ) (Matrix.nonsing_inv_mul G D)
    change (∑ k:Ix4,G⁻¹ 0 k*G k i.succ)=(1:Matrix Ix4 Ix4 ℝ) 0 i.succ at h
    rw [Fin.sum_univ_succ,Matrix.one_apply_ne (Ne.symm (Fin.succ_ne_zero i))] at h
    change G⁻¹ 0 0*(z.1^2*B i)+(∑ k:Ix3,G⁻¹ 0 k.succ*G k.succ i.succ)=0 at h
    change (∑ k:Ix3,G⁻¹ 0 k.succ*G k.succ i.succ)= -(G⁻¹ 0 0)*z.1^2*B i
    linear_combination h
  have U : J=R*W⁻¹:=by
    calc
      _=J*(W*W⁻¹):=by rw [Matrix.mul_nonsing_inv _ H,Matrix.mul_one]
      _=(J*W)*W⁻¹:=(Matrix.mul_assoc _ _ _).symm
      _=_:=by rw [E]
  unfold knActualCompactMixedInverseProfile
  change J 0 j=z.1^2*(-(G⁻¹ 0 0)*∑ i:Ix3,B i*(W⁻¹) i j)
  rw [U,Matrix.mul_apply,←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (-(G⁻¹ 0 0)*z.1^2*B i)*(W⁻¹) i j=
    z.1^2*-(G⁻¹ 0 0)*(B i*(W⁻¹) i j)
  ring

theorem kn_actual_same_compact_inverse_and_clock_coefficients_smooth (P:Parameters) (i:Ix3) :
    ContDiffOn ℝ ∞ (fun z=>knActualCompactMixedInverseProfile P z i) (knActualCompactADMRoom P) ∧
    ContDiffOn ℝ ∞ (knActualCompactClockLapse P) (knActualCompactADMRoom P) := by
  let W:=knActualCompactADMRoom P
  obtain ⟨_,_,D,H⟩:=kn_actual_same_compact_ADM_room_inverse_functions P
  have G:ContDiffOn ℝ ∞ (fun z=>((knActualCompactPhysicalMatrix P z)⁻¹) 0 0) W:=
    (D 0 0).mono inter_subset_left
  constructor
  · apply G.neg.mul
    apply ContDiffOn.sum (s:=Finset.univ)
    intro j _
    exact ((kn_actual_same_cartesian_compact_profiles_are_smooth P j j).2.mono
      (show W⊆knActualFarProfileRoom P from inter_subset_left.trans inter_subset_left)).mul
      ((H j i).mono inter_subset_left)
  · apply (G.neg.sqrt (fun z hz=>neg_ne_zero.mpr (ne_of_lt hz.2.2))).inv
    intro z hz
    exact (Real.sqrt_pos.mpr (neg_pos.mpr hz.2.2)).ne'

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_compact_inverse_mixed_row_factors
#print axioms EMClassification.KNConverse.kn_actual_same_compact_inverse_and_clock_coefficients_smooth
