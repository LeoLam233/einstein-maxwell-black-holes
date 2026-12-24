
import TOD2_ANY_END_KID_ALL_TRUE_DIRECTIONAL_SLOPES_R3
import TOD2_NORM_ORIGINAL_KID_COMMON_ACTUAL_LIMIT_R13

/-! The asymptotic rotation/boost is one limit of the actual raw-H
Killing transport package on an arbitrary marked end. This theorem
does not remove the nonzero skew case nor impose a causal sign. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.original_arbitrary_end_has_common_skew_and_actual_radial_slopes
    (Q:OriginalKIDEndContext (M:=M) (S:=S)) :
    let T:=Q.normOriginalKIDValueVec
    let L:=Q.normOriginalKIDSkewVec
    let α:=Q.selectedEnd.exponent
    ∃ R>max Q.R 1,∃ C>0,∃ J:Ix4×Ix4→ℝ,
      (∀ x:E,R≤‖x‖→‖T x‖/‖x‖+‖L x‖≤C ∧ ‖L x-J‖≤C*‖x‖^(-α:ℝ)) ∧
      ∀ u:E,‖u‖=1→
        Tendsto (fun r:ℝ=>L (r • u)) atTop (𝓝 J) ∧
        Tendsto (fun r:ℝ=>fderiv ℝ T (r • u) u) atTop (𝓝 (anyEndKIDDirectionalSkew u J)) ∧
        Tendsto (fun r:ℝ=>r⁻¹ • T (r • u)) atTop (𝓝 (anyEndKIDDirectionalSkew u J)) := by
  intro T L α
  let e := endUnitAxis (0:Ix3)
  let b := endUnitAxis (1:Ix3)
  have ha : 0<α := Q.selectedEnd.af.1
  have eu : ‖e‖=1 := norm_original_end_axis_unit 0
  have bu : ‖b‖=1 := norm_original_end_axis_unit 1
  have es : e≠0 := fun h=>by rw [h,norm_zero] at eu; linarith only [eu]
  have bs : b≠0 := fun h=>by rw [h,norm_zero] at bu; linarith only [bu]
  have eb : inner ℝ e b=0 := norm_original_end_axes_zero_one_orthogonal
  obtain ⟨A,hA,D,d0,F⟩ := Q.norm_original_KID_vector_producer
  have transport (x:E) (hx:A<‖x‖) :
      (ContDiffAt ℝ 1 T x∧ContDiffAt ℝ 1 L x)∧
      ‖fderiv ℝ T x‖≤D*‖L x‖+D*‖x‖^(-1-α:ℝ)*‖T x‖∧
      ‖fderiv ℝ L x‖≤D*‖x‖^(-2-α:ℝ)*‖T x‖+D*‖x‖^(-1-α:ℝ)*‖L x‖ :=
    ⟨(F x hx).1,(F x hx).2.1,(F x hx).2.2.1⟩
  obtain ⟨R,rA,r0,B,B0,J,JL,LP,TG⟩ :=
    norm_KID_actual_common_skew_limit T L A α D ha d0.le e e b eu es bs eb transport
  let C:=1+B+D*B/α
  have ca : 0≤D*B/α := by positivity
  have C0 : 0<C := by linarith only [B0,ca]
  have twice : R≤2*R := by linarith only [r0]
  refine ⟨2*R,(hA.trans_lt rA).trans_le twice,C,C0,J,?_,?_⟩
  · intro x hx
    exact ⟨(TG x (twice.trans hx)).trans (by dsimp [C];linarith only [ca]),
      (LP x hx).trans (mul_le_mul_of_nonneg_right
        (by dsimp [C];linarith only [B0]) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  · intro u U
    refine ⟨JL u U,anyEnd_KID_same_true_ray_derivative_and_secant
      T L J u U R α B D r0 ha B0 d0.le (JL u U) ?_⟩
    intro x X
    have Fd := F x (rA.trans_le X)
    have Tg := TG x X
    have Bx : ‖T x‖/‖x‖≤B :=
      (le_add_of_nonneg_right (norm_nonneg (L x))).trans Tg
    exact ⟨Fd.1.1,Bx,Fd.2.2.2⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.original_arbitrary_end_has_common_skew_and_actual_radial_slopes
