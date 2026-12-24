import TOD6_OTHER_END_ACTUAL_THE_GENUINE_AFFINE_TIME_AND_HEIGHT_CHANGE_HAS_A_SINGLE_VALUED_RECONSTRUCTION_OF_EVERY_ORIGINAL_TUBE_PARAMETER_WITH_A_TRUE_C2_INVERSE_AND_REAL_VERTICAL_PRICE_R4
import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_CLOCK_LOCAL_PULLBACK
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {B:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
theorem the_true_affine_reconstruction_reads_the_complete_original_graph_tangent_on_its_time_screen_and_height_columns
    (κ:ℝ→ℝ) (hκ:ContDiff ℝ 1 κ) (q:ℝ×(B×ℝ)) (v:B) (speed:ℝ):
    let A:=horizonActualInfiniteAffineMap (B:=B) κ
    let J:=actualAffineOriginalParameterReconstruction (B:=B) κ
    let z:=A q
    let P:=horizonGeneratorAffineFactor κ q.1
    fderiv ℝ J z ((1,v),speed)=(1/P,(v,P*speed+κ q.1*z.2)):=by
  let Φ:=horizonGeneratorAffineClock κ
  let P:=horizonGeneratorAffineFactor κ
  let ψ:=Function.invFun Φ
  let A:=horizonActualInfiniteAffineMap (B:=B) κ
  let J:=actualAffineOriginalParameterReconstruction (B:=B) κ
  let z:=A q
  let t:=fun r:ℝ=>Φ q.1+r
  let b:=fun r:ℝ=>z.1.2+r • v
  let u:=fun r:ℝ=>z.2+r*speed
  let g:=fun r:ℝ=>((t r,b r),u r)
  let h:=fun r:ℝ=>ψ (t r)
  obtain ⟨li,hψ⟩:=actual_global_inverse_of_the_true_affine_clock_is_local_C2_with_the_reciprocal_real_orbit_derivative κ hκ
  change (∀ s:ℝ,ψ (Φ s)=s) at li
  have t0:t 0=Φ q.1:=add_zero _
  have h0:h 0=q.1:=by change ψ (t 0)=q.1;rw [t0,li]
  have u0:u 0=z.2:=by simp [u]
  have g0:g 0=z:=by change ((t 0,b 0),u 0)=z;rw [t0,u0];simp only [b,zero_smul,add_zero];rfl
  have dt:HasDerivAt t 1 0:=(hasDerivAt_id (0:ℝ)).const_add _
  have dbRaw:HasDerivAt b ((1:ℝ) • v) 0:=((hasDerivAt_id (0:ℝ)).smul_const v).const_add z.1.2
  rw [one_smul] at dbRaw
  have db:HasDerivAt b v 0:=dbRaw
  have duRaw:HasDerivAt u ((1:ℝ)*speed) 0:=((hasDerivAt_id (0:ℝ)).mul_const speed).const_add z.2
  rw [one_mul] at duRaw
  have du:HasDerivAt u speed 0:=duRaw
  have dg:HasDerivAt g ((1,v),speed) 0:=(dt.prodMk db).prodMk du
  have dh₁:HasDerivAt ψ (P q.1)⁻¹ (t 0):=t0.symm ▸ (hψ q.1).2.2
  have dh:HasDerivAt h (P (h 0))⁻¹ 0:=by
    rw [h0]
    have raw:HasDerivAt h ((P q.1)⁻¹*1) 0:=dh₁.comp 0 dt
    rw [mul_one] at raw
    exact raw
  have dR:=horizon_actual_affine_height_inverse_derivative κ hκ.continuous u h 0 speed du dh
  rw [h0,u0] at dR
  have ds:HasDerivAt h (1/P q.1) 0:=by simpa only [h0,one_div] using dh
  have dMap:HasDerivAt (J ∘ g) (1/P q.1,(v,P q.1*speed+κ q.1*z.2)) 0:=
    ds.prodMk (db.prodMk dR)
  have hJ:ContDiffAt ℝ (1+1) J z:=((the_true_infinite_affine_reconstruction_has_one_global_left_inverse_and_local_right_inverse_with_actual_height_derivative (B:=B) κ hκ).2 q).1
  have hdJ:HasFDerivAt J (fderiv ℝ J z) (g 0):=g0.symm ▸ (hJ.differentiableAt (by norm_num)).hasFDerivAt
  exact (hdJ.comp_hasDerivAt 0 dg).unique dMap
end
end EMClassification
#print axioms EMClassification.the_true_affine_reconstruction_reads_the_complete_original_graph_tangent_on_its_time_screen_and_height_columns
