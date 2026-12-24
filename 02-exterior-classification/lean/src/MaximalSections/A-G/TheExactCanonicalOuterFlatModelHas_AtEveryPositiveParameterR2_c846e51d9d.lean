
import C30RTod5TheActualCanonicalCartesianOuterModelHasOnePhysicalNegativeTimeMarginOnEveryClosedPositiveBand
import C30RTod5TheWholeActualHarmonicFarEndUsesOneRadiusBeforeChoosingAnyReceivingAngleForItsTrueFlatSwitch

namespace EMClassification.Tod4
open Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinClifford
open scoped BigOperators
noncomputable section

theorem c30rTod5_the_canonical_actual_flat_outer_model_has_its_literal_inverse_time_and_radial_screen_slots (s:ℝ)(sp:0<s):
    let a:=c30rTod5TrueADMEndH s
    let q:=c30rTod5TrueADMEndQ s
    (c30rTod5CanonicalUnitOuterCartesianModel s)⁻¹=
      c30rTod5ActualTimeSpatialBlock (-q^2/a) (a⁻¹ • (1:Matrix Ix3 Ix3 ℝ)):=by
  intro a q
  let M:=c30rTod5CanonicalUnitOuterCartesianModel s
  let V:=c30rTod5ActualTimeSpatialBlock (-q^2/a) (a⁻¹ • (1:Matrix Ix3 Ix3 ℝ))
  have ap:0<a:=by unfold a c30rTod5TrueADMEndH; positivity
  have qp:0<q:=by unfold q c30rTod5TrueADMEndQ; positivity
  have det:IsUnit M.det:=isUnit_iff_ne_zero.mpr
    (c30rTod5_the_actual_cartesian_cap_model_has_its_true_affine_time_and_complete_lorentz_sign_at_each_positive_parameter s sp).1.ne
  have d (i j:Ix4):M i j=if i=j then Fin.cases (a*(-(1/q)^2)) (fun _=>a) i else 0:=by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [M,c30rTod5CanonicalUnitOuterCartesianModel,c30rTod5ActualTimeSpatialBlock,Matrix.one_apply,a,q] <;>
        exact fun z=>((Fin.succ_ne_zero _) z.symm).elim
  have r (i j:Ix4):V i j=if i=j then Fin.cases (-q^2/a) (fun _=>a⁻¹) i else 0:=by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [V,c30rTod5ActualTimeSpatialBlock,Matrix.one_apply] <;>
        exact fun z=>((Fin.succ_ne_zero _) z.symm).elim
  have square:M*V=1:=by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [d,ite_mul,zero_mul]
    rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _),r,Matrix.one_apply]
    by_cases ij:i=j
    · rw [if_pos ij,if_pos ij]
      cases i using Fin.cases
      · change (a*(-(1/q)^2))*(-q^2/a)=1
        field_simp [ap.ne',qp.ne']
        <;> ring
      · change a*a⁻¹=1
        exact mul_inv_cancel₀ ap.ne'
    · rw [if_neg ij,if_neg ij,mul_zero]
  change M⁻¹=V
  calc
    M⁻¹=M⁻¹*(M*V):=by rw [square,Matrix.mul_one]
    _=V:=by rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul M det,Matrix.one_mul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_canonical_actual_flat_outer_model_has_its_literal_inverse_time_and_radial_screen_slots
