import C30RSeatSpin.OriginalPhysicalTheSameLocalAngularFrameRosterAssemblesOneContinuousQuaternionCocycleOnAllTrueOverlapsR2
import C30RSeatSpin.OriginalPhysicalEveryTrueMeasuredAngularRoomHasItsOwnOrthonormalAngleLineInTheSameNativeDirectionBundleR2

/-! Two real oriented orthonormal frames in the very same angular metric
give their plane comparison by the actual metric pairings; all phases
of their unit circles agree after the genuine overlap angle shift. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology PairedGeometry SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Ang" => OriginalNativeAnglePlane

def actualNativeAngularPairDet (u v : Ang) : ℝ := u.1*v.2-u.2*v.1

theorem the_same_two_oriented_orthonormal_angular_pairs_read_their_actual_unit_comparison_by_the_original_metric_and_preserve_every_real_angle
    (K : Ang→L[ℝ] Ang→L[ℝ]ℝ) (a b u v : Ang)
    (a₁ : K a a=1) (b₁ : K b b=1) (o₁ : K a b=0) (o₂ : K b a=0)
    (u₁ : K u u=1) (v₁ : K v v=1) (o₃ : K u v=0)
    (hands : 0<actualNativeAngularPairDet a b*actualNativeAngularPairDet u v) :
    let c := K a u
    let s := K b u
    c^2+s^2=1 ∧ u=c•a+s•b ∧ v=(-s)•a+c•b ∧
    ∀θ,Real.cos (Real.pi*θ)=c→Real.sin (Real.pi*θ)=s→∀t,
      Real.cos (Real.pi*(θ+t)) • a+Real.sin (Real.pi*(θ+t)) • b=
        Real.cos (Real.pi*t) • u+Real.sin (Real.pi*t) • v := by
  intro c s
  let Δ := actualNativeAngularPairDet a b
  have nz : Δ≠0 := by
    intro h
    change 0<Δ*actualNativeAngularPairDet u v at hands
    rw [h,zero_mul] at hands
    exact (lt_irrefl 0) hands
  have exp (w : Ang) : w=(K a w) • a+(K b w) • b := by
    have cr : Δ • w=actualNativeAngularPairDet w b • a+actualNativeAngularPairDet a w • b := by
      ext <;> simp [Δ,actualNativeAngularPairDet] <;> ring
    have l := congrArg (K a) cr
    have r := congrArg (K b) cr
    simp only [map_add,map_smul,smul_eq_mul,a₁,b₁,o₁,o₂,mul_one,mul_zero,add_zero,zero_add] at l r
    rw [←l,←r, mul_smul,mul_smul,←smul_add] at cr
    apply Prod.ext
    · have e := congrArg Prod.fst cr
      exact mul_left_cancel₀ nz e
    · have e := congrArg Prod.snd cr
      exact mul_left_cancel₀ nz e
  let d := K a v
  let e := K b v
  have ue : u=c•a+s•b := exp u
  have ve : v=d•a+e•b := exp v
  have bil (x y z w : ℝ) : K (x•a+y•b) (z•a+w•b)=x*z+y*w := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,a₁,b₁,o₁,o₂,
      mul_zero,mul_one,zero_add,add_zero]
    ring
  have uu : c^2+s^2=1 := by
    rw [ue,bil] at u₁
    nlinarith only [u₁]
  have vv : d^2+e^2=1 := by
    rw [ve,bil] at v₁
    nlinarith only [v₁]
  have uv : c*d+s*e=0 := by rw [ue,ve,bil] at o₃; exact o₃
  have det : actualNativeAngularPairDet u v=Δ*(c*e-s*d) := by
    rw [ue,ve]
    simp [Δ,actualNativeAngularPairDet]
    ring
  have sign : 0<c*e-s*d := by
    rw [det,←mul_assoc,←sq] at hands
    exact ((mul_pos_iff.mp hands).resolve_right (fun h=>not_lt_of_ge (sq_nonneg Δ) h.1)).2
  have det1 : c*e-s*d=1 := by
    have h : (c*e-s*d)^2=(c^2+s^2)*(d^2+e^2)-(c*d+s*e)^2 := by ring
    rw [uu,vv,uv] at h
    nlinarith only [h,sign]
  have d₀ : d= -s := by
    calc
      _=(c^2+s^2)*d := by rw [uu,one_mul]
      _=c*(c*d+s*e)-s*(c*e-s*d) := by ring
      _=_ := by rw [uv,det1]; ring
  have e₀ : e=c := by
    calc
      _=(c^2+s^2)*e := by rw [uu,one_mul]
      _=s*(c*d+s*e)+c*(c*e-s*d) := by ring
      _=_ := by rw [uv,det1]; ring
  have vf : v=(-s)•a+c•b := by rw [ve,d₀,e₀]
  refine ⟨uu,ue,vf,?_⟩
  intro θ hc hs t
  rw [mul_add,Real.cos_add,Real.sin_add,hc,hs,ue,vf]
  ext <;> simp <;> ring

theorem actual_native_two_dimensional_metric_pairing_is_jointly_continuous_in_both_true_moving_columns
    {Y : Type*} [TopologicalSpace Y] (K : Y→Ang→L[ℝ] Ang→L[ℝ]ℝ)
    (cts : ∀u v : Ang,Continuous (fun y=>K y u v)) (a b : C(Y,Ang)) :
    Continuous (fun y=>K y (a y) (b y)) := by
  let u : Ang := (1,0)
  let v : Ang := (0,1)
  have ex (x : Ang) : x=x.1•u+x.2•v := by ext <;> simp [u,v]
  have h (y : Y) : K y (a y) (b y) =
      (a y).1*(b y).1*K y u u+(a y).1*(b y).2*K y u v+
        (a y).2*(b y).1*K y v u+(a y).2*(b y).2*K y v v := by
    have pa := ex (a y)
    have pb := ex (b y)
    conv_lhs => rw [pa,pb]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  have a₁ : Continuous (fun y=>(a y).1) := continuous_fst.comp a.continuous
  have a₂ : Continuous (fun y=>(a y).2) := continuous_snd.comp a.continuous
  have b₁ : Continuous (fun y=>(b y).1) := continuous_fst.comp b.continuous
  have b₂ : Continuous (fun y=>(b y).2) := continuous_snd.comp b.continuous
  have pc := (((a₁.mul b₁).mul (cts u u)).add ((a₁.mul b₂).mul (cts u v))).add ((a₂.mul b₁).mul (cts v u))
  exact (pc.add ((a₂.mul b₂).mul (cts v v))).congr (fun y=>(h y).symm)

#print axioms the_same_two_oriented_orthonormal_angular_pairs_read_their_actual_unit_comparison_by_the_original_metric_and_preserve_every_real_angle
#print axioms actual_native_two_dimensional_metric_pairing_is_jointly_continuous_in_both_true_moving_columns
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
