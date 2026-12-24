import integration_tod3.StationaryActualWrittenSelfDual
import TOD4_ACTUAL_HODGE_EIGEN_WEDGE_R6

/-! Exact Hodge sign for the original radial and angular form pair.
The two pullbacks use ONE oriented frame of ONE actual Lorentz metric. -/
namespace EMClassification.KNConverse
open Tod4 EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "M4" => (Matrix (Fin 4) (Fin 4) ℝ)

def originalKNRadialUnitTwo : M4 := orthoEM2 ![-1,0,0] ![0,0,0]
def originalKNAngularUnitTwo : M4 := orthoEM2 ![0,0,0] ![1,0,0]

theorem kn_oriented_flat_two_forms_are_actual_Hodge_pair :
    physicalPointDual ηLorentzFour originalKNRadialUnitTwo 1=originalKNAngularUnitTwo ∧
    physicalPointDual ηLorentzFour originalKNAngularUnitTwo 1= -originalKNRadialUnitTwo := by
  constructor
  · unfold originalKNRadialUnitTwo originalKNAngularUnitTwo
    rw [actualHodge_flat_electric_magnetic,one_smul]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [orthoEM2]
  · unfold originalKNAngularUnitTwo
    rw [actualHodge_flat_electric_magnetic,one_smul]
    apply Matrix.ext
    intro i j
    rw [show (-originalKNRadialUnitTwo) i j= -(originalKNRadialUnitTwo i j) from rfl]
    fin_cases i <;> fin_cases j <;> norm_num [originalKNRadialUnitTwo,orthoEM2]

def originalKNOrientedFramePencil (Jf:SpaceTimeModel→M4) : SpaceTimeModel→Two :=
  fun x=>complexPhysicalPair
    ((Jf x).transpose*originalKNRadialUnitTwo*(Jf x))
    ((Jf x).transpose*originalKNAngularUnitTwo*(Jf x))

theorem kn_oriented_original_frame_pair_is_physically_self_dual
    (g:Cov2) (Jf:SpaceTimeModel→M4) (x:SpaceTimeModel) (ori:0<(Jf x).det)
    (read:g x=(Jf x).transpose*ηLorentzFour*(Jf x)) :
    IsWrittenSelfDual g (originalKNOrientedFramePencil Jf) x := by
  let J := Jf x
  let P := originalKNOrientedFramePencil Jf
  have U : IsUnit J.det := isUnit_iff_ne_zero.mpr ori.ne'
  have Hη : ηLorentzFour.det<0 := by rw [ηLorentzFour_det];norm_num
  have Hg : (g x).det<0 := by
    rw [read]
    exact lorentzMetric_det_negative _ _ Hη U.ne_zero
  have h₁ : readRealTwo P x=J.transpose*originalKNRadialUnitTwo*J := by
    apply Matrix.ext
    intro i j
    simp [readRealTwo,P,originalKNOrientedFramePencil,complexPhysicalPair,J,Complex.mul_re]
  have h₂ : readImagTwo P x=J.transpose*originalKNAngularUnitTwo*J := by
    apply Matrix.ext
    intro i j
    simp [readImagTwo,P,originalKNOrientedFramePencil,complexPhysicalPair,J,Complex.mul_im]
  have hR := physicalPointDual_covariant ηLorentzFour (g x) originalKNRadialUnitTwo
    (readRealTwo P x) J 1 1 (Or.inl rfl) (Or.inl rfl) Hη Hg read h₁
    (by simpa only [one_mul] using ori)
  have hA := physicalPointDual_covariant ηLorentzFour (g x) originalKNAngularUnitTwo
    (readImagTwo P x) J 1 1 (Or.inl rfl) (Or.inl rfl) Hη Hg read h₂
    (by simpa only [one_mul] using ori)
  obtain ⟨s,t⟩ := kn_oriented_flat_two_forms_are_actual_Hodge_pair
  rw [s,←h₂] at hR
  rw [t,Matrix.mul_neg,Matrix.neg_mul,←h₁] at hA
  change IsWrittenSelfDual g P x
  constructor
  · apply Matrix.ext
    intro i j
    have h := congrArg (fun A:M4=>A i j) hR
    rwa [physicalPointDual_eq_coord g (readRealTwo P) x 1 i j,one_mul] at h
  · apply Matrix.ext
    intro i j
    have h := congrArg (fun A:M4=>A i j) hA
    rwa [physicalPointDual_eq_coord g (readImagTwo P) x 1 i j,one_mul] at h

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_oriented_flat_two_forms_are_actual_Hodge_pair
#print axioms EMClassification.KNConverse.kn_oriented_original_frame_pair_is_physically_self_dual
