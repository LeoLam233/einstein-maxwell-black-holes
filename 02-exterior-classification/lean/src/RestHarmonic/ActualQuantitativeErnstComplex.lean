import integration_tod3.RestActualQuantitativeErnstRealFirst
import integration_tod3.PairedFluxActualSameUnitErnstPRatioFirst

/-! The zeroth and first logarithmic critical rates of the original
complex Ernst pair.  The imaginary Ernst rate comes from the true
normalized integral of the corrected Killing one-form, rather than
from an independent small imaginary function. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 RestNewton
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000

def restActualComplexCriticalFirstAt (E Φ : SpaceModel→ℂ)
    (m : ℝ) (β : ℂ) (K : ℝ) (x : SpaceModel) : Prop :=
  let r := ‖x‖
  ‖E x-1+(m/r:ℝ)‖≤K*((1+Real.log r)/r^2) ∧
  ‖Φ x-β/(r:ℂ)‖≤K*((1+Real.log r)/r^2) ∧
  ∀ i : Ix3,
    ‖(fderiv ℝ E x) (endUnitAxis i)-(m*r^(-3:ℝ)*x i:ℝ)‖≤K*((1+Real.log r)/r^3) ∧
    ‖(fderiv ℝ Φ x) (endUnitAxis i)+β*(r^(-3:ℝ)*x i:ℝ)‖≤K*((1+Real.log r)/r^3)

theorem rest_actual_log_complex_from_two_real_reads (z : ℂ) (A B : ℝ)
    (u : |z.re|≤A) (v : |z.im|≤B) : ‖z‖≤A+B := by
  have H : ‖z‖≤|z.re|+|z.im| := by
    calc
      _=‖(z.re:ℂ)+(z.im:ℂ)*Complex.I‖ := congrArg norm (Complex.re_add_im z).symm
      _≤‖(z.re:ℂ)‖+‖(z.im:ℂ)*Complex.I‖ := norm_add_le _ _
      _=_ := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact H.trans (add_le_add u v)

theorem rest_actual_original_Ernst_same_complex_critical_first
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    let E := fun x=>C.ernst Q.ψ (restTimeWrittenSlice τ x)
    let Φ := fun x=>C.complexPotential (restTimeWrittenSlice τ x)
    let β := (L.coefficient (.inr false):ℂ)+Complex.I*(L.coefficient (.inr true):ℂ)
    ∃ R≥1,∃ K≥0,∀ x : SpaceModel,R<‖x‖→
      DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ Φ x ∧
      restActualComplexCriticalFirstAt E Φ (L.coefficient (.inl (0,0))) β K x := by
  intro E Φ β
  obtain ⟨B,B₀,H⟩ := rest_actual_true_critical_log_zeroth_first_uniform L
  obtain ⟨A,A₀,HPure⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  obtain ⟨R₀,D,D₀,HD⟩ := rest_actual_original_Ernst_real_first_true_log_rate L Q tail
  obtain ⟨R₁,R₁one,F,F₀,HF⟩ := rest_actual_same_end_corrected_twist_d_log L tail
  obtain ⟨R₂,G,G₀,HG⟩ := rest_actual_original_normalized_twist_on_full_far_end L Q tail
  let R := max (max (2*L.radius) 2) (max S (max R₀ (max R₁ R₂)))
  let K := 2*B+2*A^2+D+F+G
  have Rmin : 1≤R := (show (1:ℝ)≤2 by norm_num).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨R,Rmin,K,by unfold K; positivity,?_⟩
  intro x hx
  let r := ‖x‖
  let z := restTimeWrittenSlice τ x
  let g := C.state τ (.inl (0,0))
  let a := C.state τ (.inr false)
  let b := C.state τ (.inr true)
  let ψ := fun y=>Q.ψ (restTimeWrittenSlice τ y)
  let m := L.coefficient (.inl (0,0))
  let e := L.coefficient (.inr false)
  let f := L.coefficient (.inr true)
  let p : ℝ := (1+Real.log r)/r^2
  let q : ℝ := (1+Real.log r)/r^3
  have rone : 1≤r := Rmin.trans hx.le
  have rpos : 0<r := zero_lt_one.trans_le rone
  have log0 : 0≤Real.log r := Real.log_nonneg rone
  have p0 : 0≤p := by unfold p; positivity
  have q0 : 0≤q := by unfold q; positivity
  have hxCommon : max (2*L.radius) 2<r := (le_max_left _ _).trans_lt hx
  have hxPure : max (2*L.radius) 1<r :=
    (max_le_max le_rfl (show (1:ℝ)≤2 by norm_num)).trans_lt hxCommon
  have hz : z∈V := tail x (((le_max_left S _).trans (le_max_right _ _)).trans_lt hx)
  have hv (k : RestPhysicalComponent) :
      |C.state τ k x-L.coefficient k*r⁻¹|≤B*p ∧
      ∀ i : Ix3,|graphDir (endUnitAxis i) (C.state τ k) x+L.coefficient k*r^(-3:ℝ)*x i|≤B*q :=
    H x hxCommon k
  have ha : |a x|≤A/r := (HPure x hxPure (.inr false)).1
  have hb : |b x|≤A/r := (HPure x hxPure (.inr true)).1
  have sq2 {c : ℝ} (h : |c|≤A/r) : |c^2|≤A^2*p := by
    have S := rest_actual_quadratic_values_and_first_cost r A c 0 rpos A₀ h (by simp; positivity)
    refine S.1.trans ?_
    unfold p
    rw [←mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos rpos)).mpr
      (by nlinarith only [mul_nonneg (sq_nonneg A) log0])
  have ψv : |ψ x|≤G*p := by
    have H := HG x (((((le_max_right R₁ R₂).trans (le_max_right R₀ _)).trans
      (le_max_right S _)).trans (le_max_right _ _)).trans hx.le)
    change |ψ x|≤G*restActualTwistRadialPrimitive r at H
    refine H.trans (mul_le_mul_of_nonneg_left ?_ G₀)
    unfold restActualTwistRadialPrimitive p
    have F : (2*Real.log r+3)/(4*r^2) = ((2*Real.log r+3)/4)/r^2 := by ring
    rw [F]
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos rpos)).mpr (by linarith only [log0])
  have zd (i j : Ix4) : DifferentiableAt ℝ (fun v=>C.metric v i j) z :=
    ((C.metricSmooth i j z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have ad : DifferentiableAt ℝ C.electric z :=
    ((C.electricSmooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have bd : DifferentiableAt ℝ C.magnetic z :=
    ((C.magneticSmooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have pd : DifferentiableAt ℝ Q.ψ z :=
    ((Q.smooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  let js := rest_time_written_slice_hasFDerivAt τ x
  have Ed : DifferentiableAt ℝ E x := by
    have I : DifferentiableAt ℝ (C.ernst Q.ψ) z := by
      unfold RestActualStationaryChart.ernst
      exact (Complex.ofRealCLM.differentiableAt.comp z (((zd 0 0).neg.sub (ad.pow 2)).sub (bd.pow 2))).add
        ((Complex.ofRealCLM.differentiableAt.comp z pd).const_mul Complex.I)
    exact I.comp x js.differentiableAt
  have Φd : DifferentiableAt ℝ Φ x := by
    have I : DifferentiableAt ℝ C.complexPotential z := by
      unfold RestActualStationaryChart.complexPotential
      exact (Complex.ofRealCLM.differentiableAt.comp z ad).add
        ((Complex.ofRealCLM.differentiableAt.comp z bd).const_mul Complex.I)
    exact I.comp x js.differentiableAt
  have Eeq : (fun y=>(E y).re)=(fun y=>1-g y-(a y)^2-(b y)^2) := by
    funext y
    unfold E RestActualStationaryChart.ernst
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,add_zero]
    simp [g,a,b,RestActualStationaryChart.state,RestActualStationaryChart.potential,
      originalRestFlatMetric,Matrix.diagonal_apply]
  have Qeq : (fun y=>(E y).im)=ψ := by
    funext y
    unfold E ψ RestActualStationaryChart.ernst
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,Complex.ofReal_re,zero_add]
  have Aeq : (fun y=>(Φ y).re)=a := by
    funext y
    simp [Φ,a,RestActualStationaryChart.complexPotential,RestActualStationaryChart.state,
      RestActualStationaryChart.potential]
  have Beq : (fun y=>(Φ y).im)=b := by
    funext y
    simp [Φ,b,RestActualStationaryChart.complexPotential,RestActualStationaryChart.state,
      RestActualStationaryChart.potential]
  have Er : |(E x).re-1+m/r|≤(B+2*A^2)*p := by
    rw [congrFun Eeq x,show 1-g x-(a x)^2-(b x)^2-1+m/r=
      -(g x-m*r⁻¹)-(a x)^2-(b x)^2 by rw [div_eq_mul_inv]; ring]
    have H := abs_sub (-(g x-m*r⁻¹)) ((a x)^2)
    rw [abs_neg] at H
    refine (abs_sub _ _).trans ?_
    nlinarith only [H,(hv (.inl (0,0))).1,sq2 ha,sq2 hb]
  have EK : (B+2*A^2)*p+G*p≤K*p := by
    unfold K
    nlinarith only [mul_nonneg B₀ p0,mul_nonneg D₀ p0,mul_nonneg F₀ p0]
  have FK : B*p+B*p≤K*p := by
    unfold K
    nlinarith only [mul_nonneg A₀ p0,mul_nonneg (sq_nonneg A) p0,
      mul_nonneg D₀ p0,mul_nonneg F₀ p0,mul_nonneg G₀ p0]
  refine ⟨Ed,Φd,?_⟩
  change ‖E x-1+(m/r:ℝ)‖≤K*p ∧ ‖Φ x-β/(r:ℂ)‖≤K*p ∧ _
  refine ⟨?_,?_,?_⟩
  · refine (rest_actual_log_complex_from_two_real_reads _ _ _ ?_ ?_).trans EK
    · simpa only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re] using Er
    · simpa only [Complex.add_im,Complex.sub_im,Complex.one_im,Complex.ofReal_im,
        sub_zero,add_zero,congrFun Qeq x] using ψv
  · have βr : (β/(r:ℂ)).re=e*r⁻¹ := by
      rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero]
      simp [β,e]
    have βi : (β/(r:ℂ)).im=f*r⁻¹ := by
      rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_add]
      simp [β,f]
    refine (rest_actual_log_complex_from_two_real_reads _ _ _ ?_ ?_).trans FK
    · simpa only [Complex.sub_re,βr,congrFun Aeq x] using (hv (.inr false)).1
    · simpa only [Complex.sub_im,βi,congrFun Beq x] using (hv (.inr true)).1
  · intro i
    let v := endUnitAxis i
    have de := SwitchedFlux.actual_outer_complex_written_direction_projects E x v Ed
    have dΦ := SwitchedFlux.actual_outer_complex_written_direction_projects Φ x v Φd
    have dt : |graphDir v ψ x|≤F*q := by
      unfold v ψ
      rw [rest_actual_on_same_slice_spatial_derivative _ τ x pd i,Q.sameDifferential z hz i]
      exact HF x (((((le_max_left R₁ R₂).trans (le_max_right R₀ _)).trans
        (le_max_right S _)).trans (le_max_right _ _)).trans_lt hx) i
    have Dp : |graphDir v (fun y=>(E y).re) x-m*r^(-3:ℝ)*x i|≤D*q :=
      HD x ((((le_max_left R₀ _).trans (le_max_right S _)).trans (le_max_right _ _)).trans_lt hx) i
    have EK' : D*q+F*q≤K*q := by
      unfold K
      nlinarith only [mul_nonneg B₀ q0,mul_nonneg (sq_nonneg A) q0,mul_nonneg G₀ q0]
    have FK' : B*q+B*q≤K*q := by
      unfold K
      nlinarith only [mul_nonneg (sq_nonneg A) q0,mul_nonneg D₀ q0,mul_nonneg F₀ q0,mul_nonneg G₀ q0]
    change ‖(fderiv ℝ E x) v-(m*r^(-3:ℝ)*x i:ℝ)‖≤K*q ∧
      ‖(fderiv ℝ Φ x) v+β*(r^(-3:ℝ)*x i:ℝ)‖≤K*q
    constructor
    · refine (rest_actual_log_complex_from_two_real_reads _ _ _ ?_ ?_).trans EK'
      · simpa only [Complex.sub_re,Complex.ofReal_re,de.1] using Dp
      · simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,de.2,Qeq] using dt
    · have br : β.re=e := by simp [β,e]
      have bi : β.im=f := by simp [β,f]
      have βr : (β*(r^(-3:ℝ)*x i:ℝ)).re=e*r^(-3:ℝ)*x i := by
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,br,mul_assoc]
      have βi : (β*(r^(-3:ℝ)*x i:ℝ)).im=f*r^(-3:ℝ)*x i := by
        rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,bi,mul_assoc]
      refine (rest_actual_log_complex_from_two_real_reads _ _ _ ?_ ?_).trans FK'
      · simpa only [Complex.add_re,βr,dΦ.1,Aeq] using (hv (.inr false)).2 i
      · simpa only [Complex.add_im,βi,dΦ.2,Beq] using (hv (.inr true)).2 i

#print axioms rest_actual_log_complex_from_two_real_reads
#print axioms rest_actual_original_Ernst_same_complex_critical_first
end
end EMClassification.Tod3.RestHarmonic
