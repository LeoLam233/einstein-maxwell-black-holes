import integration_tod3.PairedFluxBoundary
import integration_tod3.PairedFluxActualPhysicalBulkPrices
import integration_tod3.SpinActualTheSameRawErnstSquareFourGenuineMaxwellRowsAndOneSmallTiltGiveTheFullUnscaledPhysicalTwoSignVectorRemainder
import integration_tod3.SpinActualTheTrueWrittenMaxwellVectorErrorAgainstTheOriginalHeightGradientPaysTheEntireUnscaledRimAndItsDerivativeBound

/-! End traces of the scalar §7 current for variable test amplitudes.
The selected end estimate is uniform for varying physical unit normals:
neither a preferred radial normal nor convergence of that moving normal
is assumed. No test amplitude is identified with the lapse. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function PairedGeometry SpinEnd SwitchedFlux EMClassification.PairedFlux
open scoped Topology
noncomputable section
set_option autoImplicit false

def testCurrent (s:ActualPairSlot) (e X:V3) (b v w:ℝ) : V3 :=
  (2*max (v^2-w^2) (s.t*(v^2+w^2))) • EStar s e b-(v^2+w^2) • cross3 X s.c

theorem compact_face_separately (s:ActualPairSlot) (e X ν:V3) (b v w:ℝ)
    (coincide:v=w) (lapse:s.n=0)
    (fields:∃a d m:ℝ,s.E₁=a • ν ∧ s.B₁=d • ν ∧ s.magnetic=m • ν) :
    dot3 ν (testCurrent s e X b v w)=0 := by
  obtain ⟨a,d,m,ea,bd,mag⟩:=fields
  have c:s.c=((m+s.a*d-s.j*a)/s.m) • ν := by
    funext i
    have row:=congrFun s.B_exact i
    rw [ea,bd,mag] at row
    simp only [qRaw,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at row ⊢
    field_simp [s.m_pos.ne']
    nlinarith only [row]
  subst w
  have t:s.t=0:=by simp [ActualPairSlot.t,ActualPairSlot.σ,lapse]
  simp [testCurrent,t,c,dot3,cross3,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

/-- Spherical source jets and the *actual* lapse first differential yield the
asymptotic signed current for both real restrictions. F can represent all
angular directions together rather than an individual ray. -/
theorem outer_actual_normal_flux
    {Y:Type*} {F:Filter Y} (s:Y→ActualPairSlot) (e X dΛ dp db da dj ν:Y→V3)
    (Λ b η v w:Y→ℝ) (H:ℝ) (hH:1≤H)
    (far:Tendsto Λ F atTop) (rate:Tendsto (fun y=>Λ y*(η y)^2) F (𝓝 0))
    (raw:∀ᶠy in F,ActualOriginalSmallTiltUnscaledMaxwellAt (s y) (e y) (X y)
      (dΛ y) (dp y) (db y) (da y) (dj y) (Λ y) (b y) (η y) H)
    (vErr:Tendsto (fun y=>(v y)^2-Λ y) F (𝓝 0))
    (wErr:Tendsto (fun y=>(w y)^2) F (𝓝 0))
    (unit:∀ᶠy in F,sq3 (ν y)=1) :
    (∀ᶠy in F,(s y).t*((v y)^2+(w y)^2)≤(v y)^2-(w y)^2) ∧
    Tendsto (fun y=> testCurrent (s y) (e y) (X y) (b y) (v y) (w y)-
      (2:ℝ) • dΛ y) F (𝓝 0) ∧
    Tendsto (fun y=>dot3 (ν y) (testCurrent (s y) (e y) (X y) (b y) (v y) (w y))-
      2*dot3 (ν y) (dΛ y)) F (𝓝 0) := by
  let V:=fun k:ℝ=>fun y:Y=>EStar (s y) (e y) (b y)-(k/2) • cross3 (X y) (s y).c
  have NN:0≤H:=zero_le_one.trans hH
  have base:=actual_spin_both_real_signed_original_Maxwell_fields_converge_to_the_actual_lapse_gradient_at_unscaled_flux_accuracy
    s e X dΛ dp db da dj Λ b η H hH far rate raw 1 (by norm_num)
  have bound (k:ℝ) (sign:|k|≤1) (i:Ix3) :
      ∀ᶠy in F,|V k y i|≤33*H := by
    filter_upwards [raw,rate.eventually_lt_const (by norm_num : (0:ℝ)<1)] with y r ηsum
    have a := actual_spin_the_real_signed_normalized_Maxwell_rows_pay_every_term_in_the_unscaled_lapse_differential
      (s y) (e y) (X y) (dp y) (db y) (da y) (dj y) (Λ y) (b y) (η y) H k
      r.high r.lapse r.small.1 r.small.2 hH sign r.square r.shear r.maxwell r.shift
      r.dpBound r.dbBound r.daBound r.djBound r.realPart r.imagPart r.rotation
    have d:|(Λ y)*((V k y) i-((s y).n⁻¹ • dp y) i)|≤32*H*((Λ y)*(η y)^2) := (a.2.2 i).2.2.2
    have plus : 0<Λ y:=zero_lt_one.trans_le r.high
    rw [abs_mul,abs_of_pos plus] at d
    have split :
        |(V k y) i-((s y).n⁻¹ • dp y) i|≤32*H := calc
      _=1*|(V k y) i-((s y).n⁻¹ • dp y) i| := (one_mul _).symm
      _≤Λ y*|(V k y) i-((s y).n⁻¹ • dp y) i| := mul_le_mul_of_nonneg_right r.high (abs_nonneg _)
      _≤32*H*((Λ y)*(η y)^2) := d
      _≤32*H := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ηsum.le (mul_nonneg (by norm_num) NN)
    have dpSq:|((s y).n⁻¹ • dp y) i|^2≤H^2 := by
      simpa only [sq_abs] using (actual_outer_sq3_component_le ((s y).n⁻¹ • dp y) i).trans r.dpBound
    have ds:= (sq_le_sq₀ (abs_nonneg _) NN).mp dpSq
    have tri:=abs_add_le ((V k y) i-((s y).n⁻¹ • dp y) i) (((s y).n⁻¹ • dp y) i)
    rw [sub_add_cancel] at tri
    linarith only [tri,ds,split]
  have cost (a:Y→ℝ) (za:Tendsto a F (𝓝 0)) (k:ℝ) (sg:|k|≤1) :
      Tendsto (fun y=>a y • V k y) F (𝓝 0) := by
    have lim:Tendsto (fun y=>|a y| *(33*H)) F (𝓝 0):=by
      simpa only [abs_zero,zero_mul] using za.abs.mul_const (33*H)
    apply actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components _ _ lim
    intro i
    filter_upwards [bound k sg i] with y hy
    change |a y*V k y i|≤_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have branch : ∀ᶠy in F,(s y).t*((v y)^2+(w y)^2)≤(v y)^2-(w y)^2 := by
    filter_upwards [far.eventually_ge_atTop 12,vErr.eventually_const_le (by norm_num : (-1:ℝ)<0),
      wErr.eventually_le_const (by norm_num : (0:ℝ)<1)] with y y1 y2 y3
    have t:=(actual_physical_slot_threshold_below_one (s y)).2
    have z:=mul_le_mul_of_nonneg_right t (add_nonneg (sq_nonneg (v y)) (sq_nonneg (w y)))
    linarith only [z,y1,y2,y3]
  have v0:=cost _ vErr 1 (by norm_num)
  have w0:=cost _ wErr (-1) (by norm_num)
  have h : Tendsto (fun y=>(2:ℝ) • ((((v y)^2-Λ y) • V 1 y + (Λ y • V 1 y-dΛ y))-
      (w y)^2 • V (-1) y)) F (𝓝 0) := by
    simpa only [add_zero,sub_zero,smul_zero] using (v0.add base |>.sub w0).const_smul (2:ℝ)
  have all : Tendsto (fun y=>testCurrent (s y) (e y) (X y) (b y) (v y) (w y)-(2:ℝ) • dΛ y) F (𝓝 0) := by
    apply h.congr'
    filter_upwards [branch] with y hy
    funext i
    simp only [testCurrent,max_eq_left hy,V,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
    ring
  have norm:∀ᶠy in F,sq3 (ν y)≤(1:ℝ)^2 := unit.mono (fun _ a=>by rw [a];norm_num)
  have contracted:=actual_spin_any_bounded_true_normal_covector_contracts_a_vanishing_unscaled_native_vector_to_zero
    ν _ 1 zero_le_one norm all
  refine ⟨branch,all,contracted.congr (fun y=>?_)⟩
  simp [dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms compact_face_separately
#print axioms outer_actual_normal_flux
end
end EMClassification.Tod3.C30RSeatFlux
