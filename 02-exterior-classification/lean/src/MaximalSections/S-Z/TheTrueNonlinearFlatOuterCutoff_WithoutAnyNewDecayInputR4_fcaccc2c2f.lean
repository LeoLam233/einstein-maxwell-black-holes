import C30RTod5GenuineNativeTemporalCutoffHasBothExactPhysicalEndsR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_static_native_block_first_inverse_column
    (a:ℝ)(h:Matrix Ix3 Ix3 ℝ)
    (D:IsUnit (c30rTod5ActualTimeSpatialBlock (-a) h).det)(ap:0<a):
    let B:=c30rTod5ActualTimeSpatialBlock (-a) h
    (B⁻¹) 0 0= -1/a ∧ ∀ i:Ix3,(B⁻¹) i.succ 0=0:=by
  intro B
  let e:Ix4→ℝ:=Fin.cases 1 (fun _=>0)
  have col (Q:Matrix Ix4 Ix4 ℝ)(i:Ix4):Q.mulVec e i=Q i 0:=by
    simp [Matrix.mulVec,dotProduct,e,Fin.sum_univ_succ]
  have t:B.mulVec e=(-a) • e:=by
    funext i
    rw [col]
    cases i using Fin.cases <;> simp [B,c30rTod5ActualTimeSpatialBlock,e]
  have v:=congrArg (fun u:Ix4→ℝ=>B⁻¹.mulVec u) t
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ D,Matrix.one_mulVec,Matrix.mulVec_smul] at v
  have p(i:Ix4):e i=(-a)*(B⁻¹) i 0:=by
    have H:=congrFun v i
    change e i=(-a)*B⁻¹.mulVec e i at H
    rwa [col] at H
  constructor
  · apply (eq_div_iff ap.ne').mpr
    have H:=p 0
    change 1=(-a)*(B⁻¹) 0 0 at H
    linarith only [H]
  · intro i
    have H:=p i.succ
    change 0=(-a)*(B⁻¹) i.succ 0 at H
    exact (mul_eq_zero.mp H.symm).resolve_left (neg_ne_zero.mpr ap.ne')

/-- When the written model endpoint is static the actual nonlinear
lapse-square/Gram/shift blend loses none of the old AF mixed-inverse
time decay: each column is multiplied by a factor between zero and
one. This is an exact property of the installed cutoff, independent
of estimated first derivatives or of the absolute norm of the shift. -/
theorem c30rTod5_the_actual_flat_outer_interpolation_contracts_every_original_mixed_inverse_time_column
    (G M:Matrix Ix4 Ix4 ℝ)(χ:ℝ)(χI:χ∈Icc (0:ℝ) 1)
    (Gt:(G⁻¹) 0 0<0)(Mt:(M⁻¹) 0 0<0)(zero:∀i:Ix3,(M⁻¹) i.succ 0=0):
    let a:=c30rTod5NativeTemporalEndpointMixedSquaredLapse G M χ
    let h:=c30rTod5NativeTemporalEndpointMixedGram G M χ
    let B:=c30rTod5ActualTimeSpatialBlock (-a) h
    let Z:=c30rTod5NativeTemporalEndpointMixedShift G M χ
    let F:=c30rTod5GenuineNativeTemporalCutoff G M χ
    let k:=((1-χ)*c30rTod5NativeTemporalEndSquaredLapse G)/a
    IsUnit B.det →
    k∈Icc (0:ℝ) 1 ∧ (F⁻¹) 0 0= -1/a ∧
    ∀i:Ix3,(F⁻¹) i.succ 0=k*(G⁻¹) i.succ 0 ∧ |(F⁻¹) i.succ 0|≤|(G⁻¹) i.succ 0|:=by
  intro a h B Z F k Bu
  let ag:=c30rTod5NativeTemporalEndSquaredLapse G
  let am:=c30rTod5NativeTemporalEndSquaredLapse M
  have gp:0<ag:=by
    change 0 < -((G⁻¹) 0 0)⁻¹
    apply neg_pos.mpr
    rw [←one_div]
    exact div_neg_of_pos_of_neg zero_lt_one Gt
  have mp:0<am:=by
    change 0 < -((M⁻¹) 0 0)⁻¹
    apply neg_pos.mpr
    rw [←one_div]
    exact div_neg_of_pos_of_neg zero_lt_one Mt
  have ap:0<a:=by
    change 0<(1-χ)*ag+χ*am
    rcases eq_or_lt_of_le χI.1 with q|q
    · rw [←q,sub_zero,one_mul,zero_mul,add_zero]
      exact gp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr χI.2) gp.le) (mul_pos q mp)
  have kl:0≤k:=div_nonneg (mul_nonneg (sub_nonneg.mpr χI.2) gp.le) ap.le
  have ku:k≤1:=by
    apply (div_le_iff₀ ap).mpr
    change (1-χ)*ag≤1*((1-χ)*ag+χ*am)
    rw [one_mul]
    exact le_add_of_nonneg_right (mul_nonneg χI.1 mp.le)
  obtain ⟨time,zero₀⟩:=c30rTod5_static_native_block_first_inverse_column a h Bu ap
  have tb:(B⁻¹) 0 0= -1/a:=time
  have zb(i:Ix3):(B⁻¹) i.succ 0=0:=zero₀ i
  have read:= (actualFilling_shift_same_true_density_and_inverse_time_slot B Z 1 Bu).2
  have fn:(F⁻¹) 0 0= -1/a:=by
    have q:=read 0 0
    change (F⁻¹) 0 0=_ at q
    simpa [actualFillingADMSpatialShift,tb] using q
  refine ⟨⟨kl,ku⟩,fn,?_⟩
  intro i
  have zz:Z i=(1-χ)*ag*(G⁻¹) i.succ 0:=by
    unfold Z c30rTod5NativeTemporalEndpointMixedShift actualFillingReadOriginalADMShift ag c30rTod5NativeTemporalEndSquaredLapse
    rw [zero i]
    ring
  have q:=read i.succ 0
  change (F⁻¹) i.succ 0=_ at q
  have qr:(F⁻¹) i.succ 0=Z i/a:=by
    rw [q]
    simp [actualFillingADMSpatialShift,zb,tb,div_eq_mul_inv] <;> ring
  have eq:(F⁻¹) i.succ 0=k*(G⁻¹) i.succ 0:=by rw [qr,zz];simp only [k,ag,div_eq_mul_inv];ring
  refine ⟨eq,?_⟩
  rw [eq,abs_mul,abs_of_nonneg kl]
  exact (mul_le_of_le_one_left (abs_nonneg _) ku)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_flat_outer_interpolation_contracts_every_original_mixed_inverse_time_column
