import TOD2_CORNER_GNC_ACTUAL_TOP_WORD_PRODUCT_LINEAR
import TOD2_CORNER_GNC_ACTUAL_CONNECTION_RADIAL_PRINCIPAL_R2

/-! The actual radial dilation r∂r has the exact integer
coefficient for the n+1 transverse Taylor word of the original
screen metric. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_radial_position_profile
    (x:SpaceTimeModel) (x0:axisRead 1 x=0) :
    (fun r=>axisRead 1 (gncRadialAffine x r))=(fun r:ℝ=>r) := by
  funext r
  have X : x 1=0 := x0
  simp [gncRadialAffine,axisRead,eAxis,X]

theorem gnc_actual_sheet_radial_dilation_first_coefficient
    (p:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (P:ContDiffOn ℝ ∞ p O) (n:ℕ) (x:SpaceTimeModel) (hx:x∈O)
    (xr:axisRead 1 x=0) :
    gncActualRealRadialWord (n+1) (fun z=>axisRead 1 z*chartPartial p z 1) x=
      (n+1:ℕ)*gncActualRealRadialWord (n+1) p x := by
  let d := fun z=>chartPartial p z 1
  have D : ContDiffOn ℝ ∞ d O := gnc_actual_smooth_partial_on_open p O o P 1
  have F : ContDiffOn ℝ ∞ (fun z=>axisRead 1 z*d z) O := ((axisRead 1).contDiff.contDiffOn).mul D
  rw [←gnc_actual_radial_word_succ_eq_commuted_derivative p n]
  change gncActualRealRadialWord (n+1) (fun z=>axisRead 1 z*d z) x=(n+1:ℕ)*gncActualRealRadialWord n d x
  rw [←gnc_actual_radial_profile_reads_actual_sheet_word _ O o F x hx,
    ←gnc_actual_radial_profile_reads_actual_sheet_word d O o D x hx n]
  let u := fun r=>d (gncRadialAffine x r)
  change _=(n+1:ℕ)*iteratedDeriv n u 0
  have U : ContDiffAt ℝ (n+1:ℕ) u 0 :=
    (gnc_actual_radial_profile_smoothAt d O o D x hx).of_le (by simp)
  have E : (fun r=>axisRead 1 (gncRadialAffine x r)*d (gncRadialAffine x r))=id*u := by
    funext r
    change axisRead 1 (gncRadialAffine x r)*u r=r*u r
    rw [congrFun (gnc_actual_radial_position_profile x xr) r]
  have M : ContDiffAt ℝ (n+1:ℕ) (id:ℝ→ℝ) 0 := contDiffAt_id
  rw [E,iteratedDeriv_mul M U,Finset.sum_eq_single 1]
  · rw [Nat.add_sub_cancel,show iteratedDeriv 1 (id:ℝ→ℝ) 0=1 by simp]
    simp
  · intro i hi h1
    have K : iteratedDeriv i (id:ℝ→ℝ) 0=0 := by
      cases i with
      | zero => rfl
      | succ k =>
        have kp : 0<k := by omega
        rw [iteratedDeriv_succ']
        have A : (deriv (id:ℝ→ℝ))=(fun _=>1) := by funext y;simp
        rw [A]
        rw [iteratedDeriv_const,ite_eq_right kp.ne']
    rw [K,mul_zero,zero_mul]
  · intro K
    exact (K (Finset.mem_range.mpr (by omega))).elim

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_position_profile
#print axioms EMClassification.WedgeEdge.gnc_actual_sheet_radial_dilation_first_coefficient