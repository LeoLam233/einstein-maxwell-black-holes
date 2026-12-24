import integration_tod3.RecoveryActualGreenSphereSteps

/-! Uniform actual one-dimensional mass cutoff profiles. The
companions equal one on the signed transition and are supported on
two adjacent strips. Thin compact faces and translated cylindrical
ends use this same family with different scales. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Recovery
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem rest_mass_actual_rise_has_uniform_derivative_after_affine_scaling :
    ∃ C : ℝ,0≤C ∧ ∀ a b r : ℝ,a<b→
      |deriv (actualMPRadialRise a b) r|≤C/(b-a) := by
  let f := actualMPRadialRise 0 1
  have fc : ContDiff ℝ ∞ f := actual_MP_rise_smooth 0 1
  have K : Continuous (fun x=>|deriv f x|) :=
    (((fc.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous).abs
  obtain ⟨z,_,M⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_isMaxOn
    (f:=fun x=>|deriv f x|) ⟨0,⟨le_rfl,zero_le_one⟩⟩ K.continuousOn
  let C := |deriv f z|
  have H (r : ℝ) : |deriv f r|≤C := by
    by_cases I : r∈Icc (0:ℝ) 1
    · exact M I
    · have E := actual_MP_rise_deriv_off_shell 0 1 r zero_lt_one I
      change deriv f r=0 at E
      rw [E,abs_zero]
      exact abs_nonneg _
  refine ⟨C,abs_nonneg _,?_⟩
  intro a b r ab
  let L := b-a
  have L0 : 0<L := sub_pos.mpr ab
  let w := fun x=>(x-a)/L
  have ew : (fun x=>f (w x))=actualMPRadialRise a b := by
    funext x
    unfold f w L actualMPRadialRise
    norm_num
  have wd : HasDerivAt w (1/L) r := ((hasDerivAt_id' r).sub_const a).div_const L
  have F := ((fc.differentiable (by simp) (w r)).hasDerivAt.comp r wd)
  change HasDerivAt (fun x=>f (w x)) _ r at F
  rw [ew] at F
  rw [F.deriv,abs_mul,abs_of_pos (div_pos zero_lt_one L0),div_eq_mul_inv,one_mul]
  exact mul_le_mul_of_nonneg_right (H _) (inv_nonneg.mpr L0.le)

theorem rest_mass_actual_companion_cutoff_support_and_gradient_price :
    ∃ C : ℝ,0≤C ∧ ∀ a b d : ℝ, a<b→0<d→
    let η := fun r=>actualMPRadialRise (a-d) a r*(1-actualMPRadialRise b (b+d) r)
    (ContDiff ℝ ∞ η) ∧ (∀ r,0≤η r ∧ η r≤1) ∧
      (∀ r∈Icc a b,η r=1) ∧ (∀ r∉Icc (a-d) (b+d),η r=0) ∧
      ∀ r,|deriv η r|≤2*C/d := by
  obtain ⟨C,C0,H⟩ := rest_mass_actual_rise_has_uniform_derivative_after_affine_scaling
  refine ⟨C,C0,?_⟩
  intro a b d ab d0 η
  have al : a-d<a := sub_lt_self a d0
  have bR : b<b+d := lt_add_of_pos_right b d0
  let f := actualMPRadialRise (a-d) a
  let g := actualMPRadialRise b (b+d)
  have F := actual_MP_rise_smooth (a-d) a
  have G := actual_MP_rise_smooth b (b+d)
  have bounds (a b r : ℝ) (ab : a<b) : 0≤actualMPRadialRise a b r ∧ actualMPRadialRise a b r≤1 := by
    have L := actual_MP_rise_mono a b ab (min_le_right a r)
    have R := actual_MP_rise_mono a b ab (le_max_right b r)
    rw [actual_MP_rise_zero a b _ ab (min_le_left a r)] at L
    rw [actual_MP_rise_one a b _ ab (le_max_left b r)] at R
    exact ⟨L,R⟩
  refine ⟨F.mul (contDiff_const.sub G),?_,?_,?_,?_⟩
  · intro r
    obtain ⟨L,L₁⟩ := bounds (a-d) a r al
    obtain ⟨R,R₁⟩ := bounds b (b+d) r bR
    exact ⟨mul_nonneg L (sub_nonneg.mpr R₁),
      (mul_le_mul L₁ (sub_le_self _ R) (sub_nonneg.mpr R₁) zero_le_one).trans_eq (one_mul 1)⟩
  · intro r hr
    change f r*(1-g r)=1
    unfold f g
    rw [actual_MP_rise_one _ _ _ al hr.1,actual_MP_rise_zero _ _ _ bR hr.2,sub_zero,one_mul]
  · intro r hr
    change f r*(1-g r)=0
    unfold f g
    by_cases h : a-d≤r
    · have K : b+d≤r := (lt_of_not_ge (fun L=>hr ⟨h,L⟩)).le
      rw [actual_MP_rise_one _ _ _ bR K,sub_self,mul_zero]
    · rw [actual_MP_rise_zero _ _ _ al (lt_of_not_ge h).le,zero_mul]
  · intro r
    have ff := (F.differentiable (by simp) r).hasDerivAt
    have gg := (G.differentiable (by simp) r).hasDerivAt
    have J := (ff.mul ((hasDerivAt_const r (1:ℝ)).sub gg)).deriv
    have K : deriv η r=deriv f r*(1-g r)+f r*(0-deriv g r) := J
    have D : |deriv f r|≤C/d := by
      have R := H (a-d) a r al
      change |deriv f r|≤C/(a-(a-d)) at R
      rw [show a-(a-d)=d by ring] at R
      exact R
    have E : |deriv g r|≤C/d := by
      have R := H b (b+d) r bR
      change |deriv g r|≤C/(b+d-b) at R
      rw [show b+d-b=d by ring] at R
      exact R
    obtain ⟨F0,F1⟩ := bounds (a-d) a r al
    obtain ⟨G0,G1⟩ := bounds b (b+d) r bR
    have f0 : 0≤f r := F0
    have gf : 0≤1-g r := sub_nonneg.mpr G1
    rw [K,zero_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg f0,abs_of_nonneg gf,abs_neg]
    have L := mul_le_mul D (sub_le_self (1:ℝ) G0) gf (div_nonneg C0 d0.le)
    have R := mul_le_mul F1 E (abs_nonneg _) zero_le_one
    calc
      _≤C/d*1+1*(C/d) := add_le_add L R
      _=_ := by ring

#print axioms rest_mass_actual_rise_has_uniform_derivative_after_affine_scaling
#print axioms rest_mass_actual_companion_cutoff_support_and_gradient_price
end
end EMClassification.Tod3.RestHarmonic
