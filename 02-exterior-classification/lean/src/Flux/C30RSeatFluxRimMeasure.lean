import _native_ldh_flux_15.C30RSeatFluxTrueGraphMetric
import integration_tod3.RestActualMassSphereAreaConormal

/-! Actual two-dimensional horizontal area on the moving ADM cuts. No chosen
angular frame is required to converge, have a pole limit, or be continuous. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem angular_frame_entry_le_one (J:SpinRealMatrix) (h:J.transpose*J=1) (i a:Ix3):|J i a|≤1:=by
  have d:=congrArg (fun A:SpinRealMatrix=>A a a) h
  have d':(∑k:Ix3,(J k a)^2)=1:=by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,←pow_two,Matrix.one_apply_eq] using d
  have single:(J i a)^2≤∑k:Ix3,(J k a)^2:=
    Finset.single_le_sum (fun k (_:k∈(Finset.univ:Finset Ix3))=>sq_nonneg (J k a)) (Finset.mem_univ i)
  rw [d'] at single
  exact abs_le.mpr ⟨by nlinarith only [single,sq_nonneg (J i a+1)],by nlinarith only [single,sq_nonneg (J i a-1)]⟩

theorem all_moving_Euclidean_angular_frames_read_the_same_physical_spherical_area_limit
    {V:Type*}{f:Filter V}(K J:V→SpinRealMatrix)(metric:Tendsto K f (𝓝 1))
    (orth:∀ᶠz in f,(J z).transpose*J z=1):
    Tendsto (fun z=>restMassNativeSphereTangentGramArea (K z) (J z)) f (𝓝 1) := by
  let C:=fun z=>K z-(1:SpinRealMatrix)
  have delta:Tendsto C f (𝓝 0):=by simpa [C] using metric.sub (tendsto_const_nhds (x:=(1:SpinRealMatrix)) (f:=f))
  have incl(a b i k:Ix3):Tendsto (fun z=>J z i a*C z i k*J z k b) f (𝓝 0):=by
    have ent: Tendsto (fun z=>C z i k) f (𝓝 0):=tendsto_pi_nhds.mp (tendsto_pi_nhds.mp delta i) k
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using ent.abs)
      (Eventually.of_forall (fun _=>abs_nonneg _))
    filter_upwards [orth] with z ho
    rw [abs_mul,abs_mul]
    calc |J z i a| * |C z i k| * |J z k b| ≤ (1*|C z i k|)*1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (angular_frame_entry_le_one _ ho _ _) (abs_nonneg _))
            (angular_frame_entry_le_one _ ho _ _) (abs_nonneg _) (by positivity)
         _= _ :=by ring
  have lost(a b:Ix3):Tendsto (fun z=>((J z).transpose*C z*J z) a b) f (𝓝 0):=by
    have inner(k:Ix3):= ((incl a b 0 k).add (incl a b 1 k)).add (incl a b 2 k)
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Fin.sum_univ_three,add_mul,
      add_zero,zero_add] using ((inner 0).add (inner 1)).add (inner 2)
  have actual(a b:Ix3):Tendsto (fun z=>((J z).transpose*K z*J z) a b) f (𝓝 ((1:SpinRealMatrix) a b)):=by
    have sum:=(lost a b).add_const ((1:SpinRealMatrix) a b)
    rw [zero_add] at sum
    apply sum.congr'
    filter_upwards [orth] with z hz
    simp [C,Matrix.mul_sub,Matrix.sub_mul,hz]
  have minor:=((actual 1 1).mul (actual 2 2)).sub ((actual 1 2).mul (actual 2 1))
  have sq := Real.continuous_sqrt.continuousAt.tendsto.comp minor
  simpa [restMassNativeSphereTangentGramArea,Function.comp_def] using sq

theorem actual_spherical_gram_area_scales_by_the_metric_factor (h J:SpinRealMatrix) (t:ℝ) (ht:0≤t):
    restMassNativeSphereTangentGramArea (t • h) J=t*restMassNativeSphereTangentGramArea h J:=by
  let G:=J.transpose*h*J
  have mat:J.transpose*(t • h)*J=t • G:=by simp [G,Matrix.mul_smul,Matrix.smul_mul]
  unfold restMassNativeSphereTangentGramArea
  rw [mat]
  change Real.sqrt (t*G 1 1*(t*G 2 2)-t*G 1 2*(t*G 2 1))=t*Real.sqrt (G 1 1*G 2 2-G 1 2*G 2 1)
  rw [show t*G 1 1*(t*G 2 2)-t*G 1 2*(t*G 2 1)=t^2*(G 1 1*G 2 2-G 1 2*G 2 1) by ring,
    Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]

theorem physical_unscaled_ADM_sphere_area_density_has_its_own_positive_mass_limit
    {V:Type*}{f:Filter V}(r L:V→ℝ)(h J:V→SpinRealMatrix)(μ:ℝ)(mp:0<μ)
    (far:Tendsto r f atTop)(ratio:Tendsto (fun z=>L z/r z) f (𝓝 μ⁻¹))
    (conf:Tendsto (fun z=>(L z)^2 • h z) f (𝓝 1))
    (orth:∀ᶠz in f,(J z).transpose*J z=1):
    Tendsto (fun z=>(r z)^2*restMassNativeSphereTangentGramArea (h z) (J z)) f (𝓝 (μ^2)) := by
  have normed:=all_moving_Euclidean_angular_frames_read_the_same_physical_spherical_area_limit _ J conf orth
  have normed':Tendsto (fun z=>(L z)^2*restMassNativeSphereTangentGramArea (h z) (J z)) f (𝓝 1):=
    normed.congr (fun z=>actual_spherical_gram_area_scales_by_the_metric_factor _ _ _ (sq_nonneg _))
  have fct:=(ratio.inv₀ (inv_ne_zero mp.ne')).pow 2
  rw [inv_inv] at fct
  have cost:=fct.mul normed'
  rw [mul_one] at cost
  apply cost.congr'
  filter_upwards [far.eventually_gt_atTop 0,ratio.eventually_const_lt (show 0<μ⁻¹ from inv_pos.mpr mp)] with z rp lp
  have lp':L z≠0:=by intro zz;rw [zz,zero_div] at lp;exact (lt_irrefl _ lp)
  field_simp [rp.ne',lp']

#print axioms physical_unscaled_ADM_sphere_area_density_has_its_own_positive_mass_limit
end
end EMClassification.Tod3.C30RSeatFlux
