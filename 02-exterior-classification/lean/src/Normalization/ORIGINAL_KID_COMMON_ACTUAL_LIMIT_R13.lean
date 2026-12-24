import TOD2_NORM_ACTUAL_KID_VECTOR_TRANSPORT_R14
import TOD2_NORM_ACTUAL_KID_COMMON_SKEW_LIMIT_R4
import TOD2_NORM_ORIGINAL_ACTUAL_ANTIPODAL_SKEW_ZERO_R4
import TOD2_NORM_KID_ZERO_SKEW_RELATIVE_PHYSICAL_RATES
import TOD2_NORM_KID_RELATIVE_COMMON_NONZERO_LIMIT_R9

/-! C30R L347–394 assembled for the same original initial
data. The limit is a single nonzero Killing component vector
and the common skew limit is eliminated, not assumed zero. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 4500
local notation "E" => SpaceModel

theorem norm_original_end_axes_zero_one_orthogonal :
    inner ℝ (endUnitAxis (0:Ix3)) (endUnitAxis (1:Ix3))=0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro j _
  have val (i : Ix3) : endUnitAxis i j=(if i=j then 1 else 0) := rfl
  rw [val 0,val 1]
  by_cases hj : (0:Ix3)=j
  · subst j
    norm_num
  · simp [hj]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_actual_Killing_common_nonzero_limit
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R>max H.R 1,∃C>0,∃p:Ix4→ℝ,p≠0 ∧
      let T := H.normOriginalKIDValueVec
      let L := H.normOriginalKIDSkewVec
      let α := H.selectedEnd.exponent
      (∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>T (r • u)) atTop (𝓝 p)) ∧
      (∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>L (r • u)) atTop (𝓝 0)) ∧
      ∀x:E,R≤‖x‖→ ‖T x‖≤C ∧ ‖T x-p‖≤C*‖x‖^(-α:ℝ) ∧
        ‖fderiv ℝ T x‖+‖L x‖≤C*‖x‖^(-1-α:ℝ) := by
  let T := H.normOriginalKIDValueVec
  let L := H.normOriginalKIDSkewVec
  let α := H.selectedEnd.exponent
  let e := endUnitAxis (0:Ix3)
  let b := endUnitAxis (1:Ix3)
  have ha : 0<α := H.selectedEnd.af.1
  have eu : ‖e‖=1 := norm_original_end_axis_unit 0
  have bu : ‖b‖=1 := norm_original_end_axis_unit 1
  have es : e≠0 := fun h=>by rw [h,norm_zero] at eu; linarith only [eu]
  have bs : b≠0 := fun h=>by rw [h,norm_zero] at bu; linarith only [bu]
  have eb : inner ℝ e b=0 := norm_original_end_axes_zero_one_orthogonal
  obtain ⟨A,hA,D,d0,F⟩ := H.norm_original_KID_vector_producer
  have transport (x:E) (hx:A<‖x‖) :
      (ContDiffAt ℝ 1 T x ∧ ContDiffAt ℝ 1 L x) ∧
      ‖fderiv ℝ T x‖≤D*‖L x‖+D*‖x‖^(-1-α:ℝ)*‖T x‖ ∧
      ‖fderiv ℝ L x‖≤D*‖x‖^(-2-α:ℝ)*‖T x‖+D*‖x‖^(-1-α:ℝ)*‖L x‖ :=
    ⟨(F x hx).1,(F x hx).2.1,(F x hx).2.2.1⟩
  obtain ⟨R₁,rA,r0,B,B0,J,JL,_,Tgrowth⟩ :=
    norm_KID_actual_common_skew_limit T L A α D ha d0.le e e b eu es bs eb transport
  have J0 : J=0 := H.norm_original_actual_common_skew_limit_zero R₁ B D r0 B0 d0.le J JL (by
    intro x hx
    have r := F x (rA.trans_le hx)
    refine ⟨r.1.1,?_,r.2.2.2⟩
    have z := Tgrowth x hx
    change ‖T x‖/‖x‖≤B
    exact (le_add_of_nonneg_right (norm_nonneg (L x))).trans z)
  have Z (u:E) (hu:‖u‖=1) : Tendsto (fun r:ℝ=>L (r • u)) atTop (𝓝 0) := J0 ▸ JL u hu
  obtain ⟨R₂,rA₂,_,Rel⟩ := norm_KID_zero_common_skew_improves_actual_relative_rates T L A α D
    ha d0.le transport Z
  let C₂ := 2*D^2/α+D
  have C₂0 : 0≤C₂ := by positivity
  have NZ (x:E) (hx:R₂<‖x‖) : T x≠0 := by
    have q := H.actualFarNormalTimeCoeff_pos x ((le_max_left H.R 1).trans_lt (hA.trans_lt (rA₂.trans hx)))
    intro z
    have u := congrFun z 0
    change H.g (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x)) (H.selectedEnd.normal x)=0 at u
    rw [u,neg_zero] at q
    exact (lt_irrefl _ q)
  obtain ⟨R₃,r₃,rp,U,U0,p,p0,lim,price,bound⟩ :=
    norm_KID_actual_relative_common_nonzero_limit T R₂ α C₂ ha C₂0 e e b eu es bs eb
      (fun x hx=>⟨(F x (rA₂.trans hx)).1.1,(Rel x hx.le).2⟩) NZ
  let C := 1+U+C₂*U/α+(2*D/α+C₂)*U
  refine ⟨2*R₃,(hA.trans_lt (rA₂.trans r₃)).trans_le (by linarith only [rp]),C,by positivity,p,p0,
    lim,Z,fun x hx=>?_⟩
  have u₁ : R₃≤‖x‖ := (by linarith only [rp] : R₃≤2*R₃).trans hx
  have u₂ : R₂≤‖x‖ := r₃.le.trans u₁
  let w := ‖x‖^(-1-α:ℝ)
  have w0 : 0≤w := Real.rpow_nonneg (norm_nonneg _) _
  have C0 : U≤C := by
    dsimp [C]
    have p : 0≤(2*D/α+C₂)*U := by positivity
    have q : 0≤C₂*U/α := by positivity
    linarith only [p,q]
  have C1 : C₂*U/α≤C := by
    dsimp [C]
    have p : 0≤(2*D/α+C₂)*U := by positivity
    linarith only [U0,p]
  have C2 : (2*D/α+C₂)*U≤C := by
    dsimp [C]
    have p : 0≤C₂*U/α := by positivity
    linarith only [U0,p]
  have T0 := bound x u₁
  have Tf := Rel x u₂
  refine ⟨T0.trans C0,(price x hx).trans (mul_le_mul_of_nonneg_right C1 (Real.rpow_nonneg (norm_nonneg _) _)),?_⟩
  calc
    _ ≤ C₂*w*‖T x‖+(2*D/α)*w*‖T x‖ := add_le_add Tf.2 Tf.1
    _ = ((2*D/α+C₂)*‖T x‖)*w := by ring
    _ ≤ ((2*D/α+C₂)*U)*w := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left T0 (by positivity)) w0
    _ ≤ C*w := mul_le_mul_of_nonneg_right C2 w0

end
end EMClassification
#print axioms EMClassification.norm_original_end_axes_zero_one_orthogonal
#print axioms EMClassification.ClassificationInput.norm_original_actual_Killing_common_nonzero_limit

