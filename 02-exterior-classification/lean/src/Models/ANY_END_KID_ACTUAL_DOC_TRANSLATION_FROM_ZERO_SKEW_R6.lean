import TOD2_ANY_END_KID_20_R3
import TOD2_ANY_END_KID_ACTUAL_FAR_ROWS_NONZERO_AT_DOC_R4
import TOD2_ANY_END_KID_ACTUAL_FAR_REGION_PRECONNECTED_R3
import TOD2_NORM_ORIGINAL_KID_COMMON_ACTUAL_LIMIT_R13

/-! The C30R §4 invocation: for the same marked end having unbounded
true DOC labels, zero common skew gives a nonzero common translation
with its O₁ decay. No causal sign of T is imposed on that end. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.original_arbitrary_DOC_end_translation_from_same_zero_skew
    (Q:OriginalKIDEndContext (M:=M) (S:=S))
    (cofinal:∀ R:ℝ,∃x:E,R<‖x‖∧Q.selectedEnd.ι x∈Q.raw.outside)
    (skew0:∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>Q.normOriginalKIDSkewVec (r • u)) atTop (𝓝 0)) :
    let T:=Q.normOriginalKIDValueVec
    let L:=Q.normOriginalKIDSkewVec
    let α:=Q.selectedEnd.exponent
    ∃R>Q.R,∃B>0,∃p:Ix4→ℝ,p≠0 ∧
      (∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>T (r • u)) atTop (𝓝 p))∧
      ∀x:E,R≤‖x‖→‖T x-p‖≤B*‖x‖^(-α:ℝ)∧
        ‖L x‖+‖fderiv ℝ T x‖≤B*‖x‖^(-1-α:ℝ) := by
  intro T L α
  obtain ⟨A,AA,C,C0,P⟩:=Q.norm_original_KID_vector_producer
  have cα : 0<α := Q.selectedEnd.af.1
  have all (x:E) (X:A<‖x‖) :
      (ContDiffAt ℝ 1 T x∧ContDiffAt ℝ 1 L x)∧
      ‖fderiv ℝ T x‖≤C*‖L x‖+C*‖x‖^(-1-α:ℝ)*‖T x‖∧
      ‖fderiv ℝ L x‖≤C*‖x‖^(-2-α:ℝ)*‖T x‖+C*‖x‖^(-1-α:ℝ)*‖L x‖ :=
    ⟨(P x X).1,(P x X).2.1,(P x X).2.2.1⟩
  obtain ⟨R,AR,r0,Qr⟩:=
    norm_KID_zero_common_skew_improves_actual_relative_rates T L A α C cα C0.le all skew0
  obtain ⟨R₀,_,cert⟩:=Q.actual_far_Killing_rows_nonzero_at_own_DOC
  obtain ⟨x,X,xDOC⟩:=cofinal (max R R₀)
  let D : ℝ := 2*(C ^ 2)/α+C
  have D0 : 0≤D := by positivity
  have relative (x:E) (X:R<‖x‖) :
      ContDiffAt ℝ 1 T x∧‖fderiv ℝ T x‖≤D*‖x‖^(-1-α:ℝ)*‖T x‖ :=
    ⟨(P x (AR.trans X)).1.1,(Qr x X.le).2⟩
  have initial : T x≠0 := cert x ((le_max_right _ _).trans_lt X) xDOC
  have oneR : 1≤R := ((le_max_right _ _).trans AA).trans AR.le
  have nz := actual_relative_KID_nowhere_zero_on_same_far_tail T R α D oneR cα D0
    (fun x X=>⟨(relative x X).1.differentiableAt (by decide),(relative x X).2⟩)
    ⟨x,(le_max_left _ _).trans_lt X,initial⟩
  let e := endUnitAxis (0:Ix3)
  let b := endUnitAxis (1:Ix3)
  have eu : ‖e‖=1 := norm_original_end_axis_unit 0
  have bu : ‖b‖=1 := norm_original_end_axis_unit 1
  have es : e≠0 := fun h=>by rw [h,norm_zero] at eu; linarith only [eu]
  have bs : b≠0 := fun h=>by rw [h,norm_zero] at bu; linarith only [bu]
  have eb : inner ℝ e b=0 := norm_original_end_axes_zero_one_orthogonal
  obtain ⟨R₁,RR,hR₁,U,U0,p,p0,lim,err,cap⟩ :=
    norm_KID_actual_relative_common_nonzero_limit T R α D cα D0 e e b eu es bs eb relative nz
  let B₁:=D*U/α
  let B₂:=((2*C/α)+D)*U
  have B10 : 0≤B₁ := by positivity
  have B20 : 0≤B₂ := by positivity
  have QR : Q.R<R := ((le_max_left _ _).trans AA).trans_lt AR
  refine ⟨2*R₁,(QR.trans RR).trans_le (by linarith only [hR₁]),
    1+B₁+B₂,by linarith only [B10,B20],p,p0,lim,?_⟩
  intro y Y
  have RY : R₁≤‖y‖ := (show R₁≤2*R₁ by linarith only [hR₁]).trans Y
  let w:=‖y‖^(-1-α:ℝ)
  have w0 : 0≤w := Real.rpow_nonneg (norm_nonneg _) _
  have H := Qr y (RR.le.trans RY)
  refine ⟨(err y Y).trans (mul_le_mul_of_nonneg_right (by linarith only [B20])
    (Real.rpow_nonneg (norm_nonneg _) _)),?_⟩
  calc
    _≤(2*C/α)*w*‖T y‖+D*w*‖T y‖ := add_le_add H.1 H.2
    _=((2*C/α)+D)*‖T y‖*w := by ring
    _≤B₂*w := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cap y RY) (by positivity)) w0
    _≤(1+B₁+B₂)*w := mul_le_mul_of_nonneg_right (by linarith only [B10]) w0

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.original_arbitrary_DOC_end_translation_from_same_zero_skew
