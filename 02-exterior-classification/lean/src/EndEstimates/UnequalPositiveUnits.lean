import C30RTod6PhysicalRegularFace
import C30RTod5TheOriginalRegularFiniteFacePaysStrictPhysicalPressureForItsOwnReflectedWrittenJetBeforeAnyC1RegularityR3
namespace EMClassification.C30RSeatEnds
open Set Filter Topology Matrix Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped BigOperators Matrix Topology
noncomputable section
set_option autoImplicit false
local notation "Ω" => ℝ × ℝ
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
def c30rTod6PhysicalNullRelabel (μ ν:ℝ): E →L[ℝ] E :=
 (axisRead 0+axisRead 1).smulRight (μ • eAxis 0)
 + (axisRead 1-axisRead 0).smulRight (ν • eAxis 1)
 + (axisRead 2).smulRight (eAxis 2) + (axisRead 3).smulRight (eAxis 3)
def c30rTod6UnequalRegularColumns (μ ν:ℝ):Mat:= !![μ,μ,0,0; -ν,ν,0,0; 0,0,1,0; 0,0,0,1]
def c30rTod6RegularBoost (μ ν:ℝ):Mat:=
 !![(μ+ν)/2,(μ-ν)/2,0,0; (μ-ν)/2,(μ+ν)/2,0,0;0,0,1,0;0,0,0,1]
def c30rTod6TrueScaledRegularPull (μ ν:ℝ)(Q:Cov2):Cov2:=
 let F:=c30rTod6PhysicalNullRelabel μ ν
 fun z i j=>chartB Q (F z) (F (eAxis i)) (F (eAxis j))
theorem c30rTod6_null_relabel_coeff (μ ν:ℝ) (i j:Ix4) :
 c30rTod6PhysicalNullRelabel μ ν (eAxis j) i=c30rTod6UnequalRegularColumns μ ν i j:=by
 fin_cases i <;> fin_cases j <;>
  simp [c30rTod6PhysicalNullRelabel,c30rTod6UnequalRegularColumns,ContinuousLinearMap.smulRight_apply,eAxis,axisRead]
  <;> ring
theorem c30rTod6_true_regular_pull_at_original_point (μ ν:ℝ)(Q:Cov2)(z:E):
 c30rTod6TrueScaledRegularPull μ ν Q z=(c30rTod6UnequalRegularColumns μ ν).transpose *
   Q (c30rTod6PhysicalNullRelabel μ ν z) * c30rTod6UnequalRegularColumns μ ν:=by
 ext i j
 change chartB Q (c30rTod6PhysicalNullRelabel μ ν z) _ _=_
 rw [chartB_eval]
 simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,c30rTod6_null_relabel_coeff]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro b _
 apply Finset.sum_congr rfl;intro a _
 ring
theorem c30rTod6_unequal_regular_gram_is_the_actual_rindler_pressure_reader
 (μ ν L:ℝ)(K:Mat)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)
 (axis:c30rTod6RegularRead K=c30rTod6DiagonalScreen L γ):
 (c30rTod6UnequalRegularColumns μ ν).transpose*K*c30rTod6UnequalRegularColumns μ ν=
 actualUnequalRindlerStaticFourGram (L*μ*ν) 1 1 1 1 γ:=by
 let B:=c30rTod6RegularBoost μ ν
 let P:=c30rTod6RegularNormalColumns
 have factor:c30rTod6UnequalRegularColumns μ ν=P*B:=by
   ext i j;fin_cases i <;> fin_cases j <;>
    norm_num [P,B,c30rTod6RegularNormalColumns,c30rTod6RegularBoost,c30rTod6UnequalRegularColumns,Matrix.mul_apply,Fin.sum_univ_four] <;> ring
 have center:P.transpose*K*P=c30rTod6DiagonalScreen L γ:=axis
 calc
  _ = B.transpose*(P.transpose*K*P)*B:=by rw [factor,Matrix.transpose_mul];simp only [Matrix.mul_assoc]
  _ = _:=by
   rw [center];ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [B,c30rTod6RegularBoost,c30rTod6DiagonalScreen,actualUnequalRindlerStaticFourGram,Matrix.mul_apply,Fin.sum_univ_four] <;>ring

theorem c30rTod6_true_positive_units_fix_angular_zero
 (μ ν:ℝ)(p:E)(p0:p 0=0)(p1:p 1=0): c30rTod6PhysicalNullRelabel μ ν p=p:=by
 apply PiLp.ext;intro i
 fin_cases i <;>
   simp [c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead,p0,p1]
   <;> ring

/-- This is the exact reading consumed by the physical pressure theorem of #1929.
Both null ruler changes are retained; no normalization μν=1 is assumed. -/
theorem c30rTod6_same_original_mark_supplies_the_unequal_regular_pressure_reader
 (Q:Cov2)(p:E)(p0:p 0=0)(p1:p 1=0)(μ ν:ℝ)
 (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)(l L:ℝ)
 (axis:c30rTod6PhysicalAxisReceipt (Q p) γ Y l L):
 c30rTod6TrueScaledRegularPull μ ν Q p=
 actualUnequalRindlerStaticFourGram (L*μ*ν) 1 1 1 1 (L • c30rTod5NativeSharpEndScreen γ Y l):=by
 rw [c30rTod6_true_regular_pull_at_original_point,c30rTod6_true_positive_units_fix_angular_zero μ ν p p0 p1]
 exact c30rTod6_unequal_regular_gram_is_the_actual_rindler_pressure_reader μ ν L (Q p)
  (L • c30rTod5NativeSharpEndScreen γ Y l) axis.2.1

open Tod3.SpinClifford Tod3.SpinWeak
theorem c30rTod6_unequal_original_regular_end_supplies_its_exact_pressure_and_floor
 (Q:Cov2)(q:SpaceModel)(q0:q 0=0)
 (μ ν:ℝ)(mup:0<μ)(nup:0<ν)
 (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)(l L:ℝ)(hl:0≤l)
 (sy:∀a b,γ a b=γ b a)(po:∀a,a≠0→0<γ a a)
 (axis:c30rTod6PhysicalAxisReceipt (Q (actualAxisRepack.symm (0,q))) γ Y l L)
 (u:SpaceModel→ℝ)(k:ℝ)(kp:0≤k)(kt:k<1)(trace:∀ᶠ x in 𝓝 q,|u x|≤k*|x 0|):
 let G:=c30rTod6TrueScaledRegularPull μ ν Q
 let J:=actualGraphFullJetDisplay u q
 let a:=fderiv ℝ u q (endUnitAxis 0)
 u q=0 ∧ |a|≤k ∧ actualGraphNativeFullJetPressure G J=(1-a^2)/(L*μ*ν) ∧
 0<(1-k^2)/(L*μ*ν) ∧ (1-k^2)/(L*μ*ν)≤actualGraphNativeFullJetPressure G J:=by
 have p0:(actualAxisRepack.symm (0,q)) 0=0:=by first | rfl | simp [actualAxisRepack]
 have p1:(actualAxisRepack.symm (0,q)) 1=0:=by first | exact q0 | simpa [actualAxisRepack] using q0
 let γs:=L • c30rTod5NativeSharpEndScreen γ Y l
 have raw:=c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry γ sy po Y l hl
 have sym(a b:Ω):γs a b=γs b a:=by
   change L*((c30rTod5NativeSharpEndScreen γ Y l) a b)=L*((c30rTod5NativeSharpEndScreen γ Y l) b a)
   rw [raw.2.1 a b]
 have pos(a:Ω)(ne:a≠0):0<γs a a:=mul_pos axis.1 (raw.2.2.2 _ ne)
 exact c30rTod5_the_true_reflected_face_jet_pays_its_strict_pressure_from_its_own_linear_height_trace_and_original_normal_screen
   u q q0 _ γs (L*μ*ν) k (mul_pos (mul_pos axis.1 mup) nup) kp kt sym pos trace
   (c30rTod6_same_original_mark_supplies_the_unequal_regular_pressure_reader Q _ p0 p1 μ ν γ Y l L axis)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_true_regular_pull_at_original_point
#print axioms EMClassification.C30RSeatEnds.c30rTod6_unequal_regular_gram_is_the_actual_rindler_pressure_reader

#print axioms EMClassification.C30RSeatEnds.c30rTod6_unequal_original_regular_end_supplies_its_exact_pressure_and_floor
