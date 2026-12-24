import integration_tod3.RecoveryActualRoundFromOriginalEnds
import TOD2_REALIZATION_KN_ACTUAL_SQUARE_IS_PUBLISHED_MODEL_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Restore the physical mass unit after the cylindrical inverse.
The developed cone radius is not the Boyer--Lindquist radius. These
two explicit inverse formulas work down to the genuine horizon, both
for d=0 and for the positive compact-face parameter. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric KNConverse
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def knActualRoundParameters (M a β d:ℝ) (m:0<M) (a0:0≤a) (unit:d^2+a^2+β^2=1):KNParameters:=
  {mass:=M,spin:=M*a,electric:=M*β,magnetic:=0,mass_pos:=m,spin_nonneg:=mul_nonneg m.le a0,
   discriminant_nonneg:=by
     have h:M^2-(M*a)^2-(M*β)^2-0^2=(M*d)^2:=by linear_combination -(M^2)*unit
     rw [h];positivity}

theorem kn_actual_reinstated_round_parameters_have_exact_unscaled_root_gap_and_original_admissible_spin
    (M a β d:ℝ) (m:0<M) (a0:0≤a) (d0:0≤d) (unit:d^2+a^2+β^2=1):
    let p:=knActualRoundParameters M a β d m a0 unit
    p.outerRadius=M+M*d ∧ p.angularMomentum=M^2*a ∧ (p.degenerate ↔ d=0) ∧
      ∀R:ℝ,p.delta (M*(1+R))=M^2*(R^2-d^2) := by
  intro p
  have h:M^2-(M*a)^2-(M*β)^2=(M*d)^2:=by linear_combination -(M^2)*unit
  have eq:p.qsq=(M*β)^2:=by simp [p,knActualRoundParameters,KNParameters.qsq]
  have gap:p.outerRadius=M+M*d:=by
    rw [KNParameters.outerRadius,eq]
    change M+Real.sqrt (M^2-(M*a)^2-(M*β)^2)=_
    rw [h,Real.sqrt_sq (mul_nonneg m.le d0)]
  refine ⟨gap,by change M*(M*a)=_;ring,?_,?_⟩
  · unfold KNParameters.degenerate
    rw [eq]
    change M^2=(M*a)^2+(M*β)^2 ↔ d=0
    constructor
    · intro v
      have z:(M*d)^2=0:=by linarith only [h,v]
      exact (mul_eq_zero.mp (by simpa using z : M*d=0)).resolve_left m.ne'
    · intro z
      rw [z,mul_zero,zero_pow (by decide:2≠0)] at h
      linarith only [h]
  · intro R
    rw [KNParameters.delta,eq]
    change (M*(1+R))^2+(M*a)^2-2*M*(M*(1+R))+(M*β)^2=_
    linear_combination -h

def knActualRoundConeRadialP (d x:ℝ):ℝ:=(x+d^2/x)/2
def knActualRoundConeRadialN (d x:ℝ):ℝ:=(x-d^2/x)/2

theorem kn_actual_cone_radial_p_and_actual_lapse_are_the_same_positive_inverse_roots
    (d x:ℝ) (d0:0≤d) (dx:d<x):
    let p:=knActualRoundConeRadialP d x
    let n:=knActualRoundConeRadialN d x
    d<p ∧ 0<n ∧ p+n=x ∧ p^2-n^2=d^2 ∧ Real.sqrt (p^2-d^2)=n := by
  intro p n
  have x0:0<x:=d0.trans_lt dx
  have hom:p-d=(x-d)^2/(2*x):=by unfold p knActualRoundConeRadialP;field_simp;ring
  have p0:d<p:=sub_pos.mp (by rw [hom];exact div_pos (sq_pos_of_pos (sub_pos.mpr dx)) (by positivity))
  have npos:0<n:=by
    have q:d^2/x<x:=(div_lt_iff₀ x0).mpr (by nlinarith only [sq_pos_of_pos (sub_pos.mpr dx),mul_nonneg d0 (sub_nonneg.mpr dx.le)])
    exact half_pos (sub_pos.mpr q)
  have sum:p+n=x:=by unfold p n knActualRoundConeRadialP knActualRoundConeRadialN;ring
  have prod:p^2-n^2=d^2:=by unfold p n knActualRoundConeRadialP knActualRoundConeRadialN;field_simp;ring
  have val:p^2-d^2=n^2:=by linarith only [prod]
  exact ⟨p0,npos,sum,prod,by rw [val,Real.sqrt_sq npos.le]⟩

theorem kn_actual_positive_lapse_equation_determines_the_unique_global_round_BL_radial_label
    (d p n:ℝ) (_d0:0≤d) (p0:0<p) (n0:0<n) (rat:p^2-n^2=d^2):
    d<p ∧ p=knActualRoundConeRadialP d (p+n) ∧ n=knActualRoundConeRadialN d (p+n) := by
  have big:d<p:=by
    by_contra! h
    have w:p^2≤d^2:=by simpa only [pow_two] using mul_self_le_mul_self p0.le h
    linarith only [rat,w,sq_pos_of_pos n0]
  have z:p+n≠0:=(add_pos p0 n0).ne'
  refine ⟨big,?_,?_⟩
  · unfold knActualRoundConeRadialP
    field_simp [z]
    linarith only [rat]
  · unfold knActualRoundConeRadialN
    field_simp [z]
    linarith only [rat]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_reinstated_round_parameters_have_exact_unscaled_root_gap_and_original_admissible_spin
#print axioms EMClassification.Tod3.Recovery.kn_actual_cone_radial_p_and_actual_lapse_are_the_same_positive_inverse_roots
#print axioms EMClassification.Tod3.Recovery.kn_actual_positive_lapse_equation_determines_the_unique_global_round_BL_radial_label
