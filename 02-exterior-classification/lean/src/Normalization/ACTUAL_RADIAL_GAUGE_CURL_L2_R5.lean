import TOD2_NORM_RADIAL_GAUGE
import TOD2_NORM_ACTUAL_RADIAL_DILATION_L2_R4
import TOD2_NORM_TRANSVERSE_PHYSICAL_WEIGHT_INTEGRABLE_R2

/-! C30R L517–523 on the same lifted planar A. The actual
radial constraint gives the signed curl formula; exact
two-dimensional scaling controls both components by one curl. -/
namespace EMClassification
open Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 4150
set_option maxHeartbeats 2000000

theorem norm_actual_radial_gauge_curl_read
    (A : NormPlane→NormPlane) (cA : ContDiff ℝ 1 A)
    (gauge : ∀x,normDot x (A x)=0) (x : NormPlane) :
    let H := killingTailPlanarCurl A
    let J := ∫s in (0:ℝ)..1,s*H (s • x)
    (A x).1= -x.2*J ∧ (A x).2=x.1*J := by
  intro H J
  have DF : Continuous (fderiv ℝ A) := (cA.fderiv_right (m:=0) (by decide)).continuous
  have cH : Continuous H :=
    (DF.clm_apply continuous_const).snd.sub (DF.clm_apply continuous_const).fst
  have point₁ (s : ℝ) : HasDerivAt (fun t:ℝ=>(t • A (t • x)).1)
      (-x.2*(s*H (s • x))) s := by
    have J := killingTail_radialGauge_time_jet A gauge x s
      (cA.differentiable (by decide) (s • x))
    have P : HasDerivAt (fun t:ℝ=>(t • A (t • x)).1)
        ((H (s • x) • (-(s*x.2),s*x.1)).1) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s J
    apply P.congr_deriv
    change H (s • x)*(-(s*x.2))= -x.2*(s*H (s • x))
    ring
  have point₂ (s : ℝ) : HasDerivAt (fun t:ℝ=>(t • A (t • x)).2)
      (x.1*(s*H (s • x))) s := by
    have J := killingTail_radialGauge_time_jet A gauge x s
      (cA.differentiable (by decide) (s • x))
    have P : HasDerivAt (fun t:ℝ=>(t • A (t • x)).2)
        ((H (s • x) • (-(s*x.2),s*x.1)).2) s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s J
    apply P.congr_deriv
    change H (s • x)*(s*x.1)=x.1*(s*H (s • x))
    ring
  have c₁ : Continuous (fun s:ℝ=> -x.2*(s*H (s • x))) := by fun_prop
  have c₂ : Continuous (fun s:ℝ=>x.1*(s*H (s • x))) := by fun_prop
  have I₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1)
    (continuous_iff_continuousAt.mpr (fun s=>(point₁ s).continuousAt)).continuousOn
    (fun s _=>point₁ s) (c₁.intervalIntegrable 0 1)
  have I₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1)
    (continuous_iff_continuousAt.mpr (fun s=>(point₂ s).continuousAt)).continuousOn
    (fun s _=>point₂ s) (c₂.intervalIntegrable 0 1)
  simp only [intervalIntegral.integral_const_mul,one_smul,zero_smul,Prod.fst_zero,Prod.snd_zero,sub_zero] at I₁ I₂
  exact ⟨I₁.symm,I₂.symm⟩

theorem norm_actual_radial_gauge_L2_paid_by_true_curl
    (A : NormPlane→NormPlane) (cA : ContDiff ℝ 1 A)
    (gauge : ∀x,normDot x (A x)=0)
    (Z : ℝ) (hZ : 0<Z)
    (sqCurl : Integrable (fun x=>(killingTailPlanarCurl A x)^2)) :
    let cost := fun x=>‖A x‖/normTransverseRadius Z x
    Integrable (fun x=>(cost x)^2) ∧
      (∫x,(cost x)^2)≤∫x,(killingTailPlanarCurl A x)^2 := by
  intro cost
  let H := killingTailPlanarCurl A
  let J := fun x:NormPlane=>∫s in (0:ℝ)..1,s*H (s • x)
  have DF : Continuous (fderiv ℝ A) := (cA.fderiv_right (m:=0) (by decide)).continuous
  have cH : Continuous H :=
    (DF.clm_apply continuous_const).snd.sub (DF.clm_apply continuous_const).fst
  obtain ⟨hJ,IJ⟩ := norm_actual_plane_radial_dilation_energy H cH sqCurl
  have cc : Continuous cost := cA.continuous.norm.div (norm_transverse_physical_radius_continuous Z)
    (fun x=>(norm_transverse_physical_radius_pos Z hZ x).ne')
  have price (x : NormPlane) : (cost x)^2≤(J x)^2 := by
    let R := normTransverseRadius Z x
    have hr : 0<R := norm_transverse_physical_radius_pos Z hZ x
    have hR : R^2=Z^2+x.1^2+x.2^2 := Real.sq_sqrt (by positivity)
    have a : |x.1|≤R := by nlinarith only [hR,sq_abs x.1,abs_nonneg x.1,hr.le,sq_nonneg Z,sq_nonneg x.2]
    have b : |x.2|≤R := by nlinarith only [hR,sq_abs x.2,abs_nonneg x.2,hr.le,sq_nonneg Z,sq_nonneg x.1]
    obtain ⟨e₁,e₂⟩ := norm_actual_radial_gauge_curl_read A cA gauge x
    have V : ‖A x‖≤R*|J x| := by
      rw [Prod.norm_def]
      apply max_le
      · rw [Real.norm_eq_abs,e₁,abs_mul,abs_neg]
        exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
      · rw [Real.norm_eq_abs,e₂,abs_mul]
        exact mul_le_mul_of_nonneg_right a (abs_nonneg _)
    have V' : cost x≤|J x| := (div_le_iff₀ hr).2 (V.trans_eq (mul_comm _ _))
    exact (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hr.le) V' 2).trans_eq (sq_abs _)
  have Q : Integrable (fun x=>(cost x)^2) := hJ.mono' (cc.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x=>by
      simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using price x)
  exact ⟨Q,(integral_mono Q hJ price).trans IJ⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_radial_gauge_curl_read
#print axioms EMClassification.norm_actual_radial_gauge_L2_paid_by_true_curl

