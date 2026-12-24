import TOD2_FORWARD_KN_ACTUAL_THE_HALF_EXTERIOR_IN_THE_ORIGINAL_POSITIVE_TRIAD_READS_THE_GENUINE_ANGULAR_HEIGHT_IN_ITS_MASS_DEPENDENT_RAW_ROUND_COORDINATES_M64
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Tod4 PairedGeometry
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

theorem kn_actual_the_true_radial_Gauss_Hodge_density_and_the_same_raw_rotation_on_the_unscaled_developed_metric_fix_the_signed_height_on_every_level_without_an_azimuthal_chart
    (r a:Tangent) (μ ρ b:ℝ) (mp:0<μ) (rp:0<ρ) (norm:sq3 r=ρ^2):
    let h:SpinRealMatrix:=(μ^2/ρ^2) • (1:SpinRealMatrix)
    let e:=(ρ^2)⁻¹ • r
    let W:=(μ^2/(ρ^2)^2*dot3 a r) • r
    knActualPhysicalSpinFluxMatrix W=b • (Real.sqrt h.det • knActualPhysicalSpinFluxMatrix (h⁻¹ *ᵥ e)) →
      b=μ*dot3 a (ρ⁻¹ • r):=by
  intro h e W raw
  have det:h.det=((μ/ρ)^3)^2:=by
    change ((μ^2/ρ^2) • (1:SpinRealMatrix)).det=_
    rw [Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]
    field_simp [rp.ne']
  have vol:Real.sqrt h.det=(μ/ρ)^3:=by
    rw [det,Real.sqrt_sq (pow_nonneg (div_pos mp rp).le 3)]
  let v:Tangent:=(μ^2)⁻¹ • r
  have hv:h *ᵥ v=e:=by
    change ((μ^2/ρ^2) • (1:SpinRealMatrix)) *ᵥ v=e
    rw [Matrix.smul_mulVec,Matrix.one_mulVec]
    funext i
    change μ^2/ρ^2*((μ^2)⁻¹*r i)=(ρ^2)⁻¹*r i
    field_simp [mp.ne',rp.ne']
  have up:h⁻¹ *ᵥ e=v:=by
    rw [←hv,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det.trans_ne (pow_ne_zero _ (pow_ne_zero _ (div_ne_zero mp.ne' rp.ne'))))),Matrix.one_mulVec]
  rw [vol,up] at raw
  have any:∃i:Ix3,r i≠0:=by
    by_contra! no
    have z:r=0:=funext no
    rw [z] at norm
    simp [sq3,dot3] at norm
    nlinarith only [norm,rp,sq_pos_of_pos rp]
  obtain ⟨i,hi⟩:=any
  have atC(w:Tangent) (j:Ix3):knActualPhysicalSpinFluxMatrix w (horizontalCyclicFirst j) (horizontalCyclicSecond j)=w j:=by fin_cases j <;> rfl
  have ri:=congrArg (fun m:SpinRealMatrix=>m (horizontalCyclicFirst i) (horizontalCyclicSecond i)) raw
  change knActualPhysicalSpinFluxMatrix W _ _=b*((μ/ρ)^3*(knActualPhysicalSpinFluxMatrix v _ _)) at ri
  rw [atC,atC] at ri
  change μ^2/(ρ^2)^2*dot3 a r*r i=b*((μ/ρ)^3*((μ^2)⁻¹*r i)) at ri
  have d:dot3 a (ρ⁻¹ • r)=ρ⁻¹*dot3 a r:=by simp [dot3,Pi.smul_apply,smul_eq_mul];ring
  rw [d]
  have eq:μ^2/(ρ^2)^2*dot3 a r=b*((μ/ρ)^3*(μ^2)⁻¹):=by
    apply mul_right_cancel₀ hi
    calc
      μ^2/(ρ^2)^2*dot3 a r*r i=b*((μ/ρ)^3*((μ^2)⁻¹*r i)):=ri
      _=(b*((μ/ρ)^3*(μ^2)⁻¹))*r i:=by ring
  calc
    b=(b*((μ/ρ)^3*(μ^2)⁻¹))*(ρ^3/μ):=by field_simp [mp.ne',rp.ne']
    _=(μ^2/(ρ^2)^2*dot3 a r)*(ρ^3/μ):=by rw [eq]
    _=μ*(ρ⁻¹*dot3 a r):=by field_simp [mp.ne',rp.ne']

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_radial_Gauss_Hodge_density_and_the_same_raw_rotation_on_the_unscaled_developed_metric_fix_the_signed_height_on_every_level_without_an_azimuthal_chart
