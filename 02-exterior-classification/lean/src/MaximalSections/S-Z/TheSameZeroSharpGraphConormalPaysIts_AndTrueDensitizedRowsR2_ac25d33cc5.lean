import C30RTod5TheActualZeroParameterSharpPressureIsExactlyTheSameOriginalOpticalTiltAndContactLapseR3
import integration_tod3.RestActualOriginalMaxGraphShearAlgebra
import TOD4_GRAPH_ACTUAL_OUTER_SAME_PHYSICAL_PRESSURE_ANNULAR_DILATION_R2

namespace EMClassification.Tod4
open Matrix
open Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000

private theorem c30rTod5_sharp_commutes_with_one_clock_column_preserving_shear
    (g S:R4)(T:V4)(s A:ℝ)(t:S *ᵥ T=T):
    let h:=S.transpose*g*S
    sharpNorm h T=sharpNorm g T ∧
      horizontalSharpMetric h T s A=S.transpose*horizontalSharpMetric g T s A*S:=by
  intro h
  have f:sharpNorm h T=sharpNorm g T:=by
    change -frameTwoEval (S.transpose*g*S) T T= -frameTwoEval g T T
    rw [frameTwoEval_pull,t]
  let v:=g *ᵥ T
  have col:h *ᵥ T=S.transpose *ᵥ v:=by
    change (S.transpose*g*S) *ᵥ T=S.transpose *ᵥ (g *ᵥ T)
    simp only [←Matrix.mulVec_mulVec,t]
  have rank:rankTerm (S.transpose *ᵥ v) (S.transpose *ᵥ v)=S.transpose*rankTerm v v*S:=by
    rw [matrix_mul_rankTerm,rankTerm_mul_matrix,←Matrix.mulVec_transpose]
  refine ⟨f,?_⟩
  change A • (h-(sharpC s (sharpNorm h T)/(sharpQ s (sharpNorm h T))^2) •
      rankTerm (h *ᵥ T) (h *ᵥ T)) =
    S.transpose*(A • (g-(sharpC s (sharpNorm g T)/(sharpQ s (sharpNorm g T))^2) • rankTerm v v))*S
  rw [f,col,rank]
  dsimp only [h]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul]

/-- Use the literal (untilted) stationary matrix, the actual graph conormal
and the same Ernst denominator. The *whole* physical normalized sharp
flux is the optical flux, with its own original orbit volume. This is a
pointwise identity, so can be differentiated as an equality of germs. -/
theorem c30rTod5_the_actual_zero_sharp_graph_conormal_reads_its_own_unscaled_optical_pressure_and_density_rows
    (f d:ℝ)(γ:Matrix Ix3 Ix3 ℝ)(θ p:Ix3→ℝ)
    (fp:0<f)(f1:f<1)(dp:0<d)(γp:0<γ.det):
    let g:=normRestStationaryCovariant f γ θ
    let q:=1-f
    let L:=d/q
    let Λ:=Real.sqrt (f/d)
    let σ:=Λ*L
    let a:=L^(-(2/3):ℝ)
    let A:=a*d
    let B:=horizontalSharpMetric g (frameUnit 0) 1 A
    let P:=stationaryGraphPressure (fun _=>B) (fun _=>p) 0
    let N:=c30rScaledPhysicalLapse 0 L P
    let G:=(Λ^2)⁻¹ • γ
    let V:=σ • (p+θ)
    let raised:=(Λ^2) • (γ⁻¹ *ᵥ V)
    let w:=N/Λ
    g.transpose=g→g.det<0→0<P→
    (P= -((horizontalSharpMetric (normRestStationaryCovariant f γ (p+θ)) (frameUnit 0) 1 A)⁻¹) 0 0) ∧
    (G *ᵥ raised=V ∧ 0<w ∧ N=Λ*w ∧ (1-V ⬝ᵥ raised)*w^2=1) ∧
    c30rLocalMassRead 0 L=(1-f)/(2*d) ∧
    0<1-actualOuterNativePressureNormSquare γ Λ σ θ p ∧
    ∀i,stationaryGraphSpatialFlux (fun _=>B) (fun _=>p) 0 i=
      actualOuterNativePressureRow γ Λ σ θ p i:=by
  intro g q L Λ σ a A B P N G V raised w gs gn P0
  let T:=frameUnit 0
  let S:=normRestStationaryShear p
  let g':=normRestStationaryCovariant f γ (p+θ)
  have Sg:S.transpose*g*S=g':=by
    change (normRestStationaryShear p).transpose*normRestStationaryCovariant f γ θ*
      normRestStationaryShear p=normRestStationaryCovariant f γ (p+θ)
    rw [rest_actual_original_graph_stationary_block_pulls,add_comm θ p]
  have ST:S *ᵥ T=T:=by
    ext i
    cases i using Fin.cases <;> simp [S,T,normRestStationaryShear,frameUnit,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have Tnorm:sharpNorm g T=f:=by
    change -frameTwoEval g (frameUnit 0) (frameUnit 0)=f
    rw [frameTwoEval_axes]
    change -(normRestStationaryCovariant f γ θ) 0 0=f
    rw [(actualS0_native_stationary_metric_time_and_mixed_rows f γ θ).1,neg_neg]
  have qp:0<q:=sub_pos.mpr f1
  have Lp:0<L:=div_pos dp qp
  have Ap:0<A:=mul_pos (Real.rpow_pos_of_pos Lp _) dp
  have Lm:0<Λ:=Real.sqrt_pos.mpr (div_pos fp dp)
  have qid:sharpQ 1 (sharpNorm g T)=q:=by rw [Tnorm];simp [sharpQ,q]
  have qpos:0<sharpQ 1 (sharpNorm g T):=qid.symm ▸ qp
  have gu:IsUnit g.det:=isUnit_iff_ne_zero.mpr gn.ne
  have Bu:IsUnit B.det:=isUnit_iff_ne_zero.mpr (horizontalSharp_actual_negative_determinant g T 1 A gs qpos Ap gn).ne
  have Bn:B.det<0:=horizontalSharp_actual_negative_determinant g T 1 A gs qpos Ap gn
  have Bs:B.transpose=B:=by
    ext i j
    have gji : g j i=g i j:=congrArg (fun m:R4=>m i j) gs
    simp only [B,horizontalSharpMetric,horizontalSharpBase,Matrix.transpose_apply,
      Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,rankTerm_slot,gji]
    ring
  have Bsym:(B⁻¹).transpose=B⁻¹:=by rw [Matrix.transpose_nonsing_inv,Bs]
  have gu':IsUnit g'.det:=by rw [←Sg,(rest_mass_actual_graph_generic_shear_conormal_and_volume g gu p).1];exact gu
  have gs':g'.transpose=g':=by
    rw [←Sg,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,gs,mul_assoc]
  have Bg:horizontalSharpMetric g' T 1 A=S.transpose*B*S:=by
    rw [←Sg]
    exact (c30rTod5_sharp_commutes_with_one_clock_column_preserving_shear g S T 1 A ST).2
  have Pwrite:P= -((horizontalSharpMetric g' T 1 A)⁻¹) 0 0:=by
    rw [Bg,(rest_mass_actual_graph_generic_shear_conormal_and_volume B Bu p).2.1]
    exact actualFilling_true_pressure_same_full_conormal_quadratic (fun _=>B) (fun _=>p) 0 Bsym
  obtain ⟨tilt,opt,mass⟩:=
    c30rTod5_the_actual_zero_parameter_sharp_contact_pressure_is_the_same_optical_tilt_balance
      f d γ (p+θ) fp f1 dp (isUnit_iff_ne_zero.mpr γp.ne') gu' gs' (Pwrite ▸ P0)
  have oo:G *ᵥ raised=V ∧ 0<w ∧ N=Λ*w ∧ (1-V ⬝ᵥ raised)*w^2=1:=by
    dsimp only [w,N]
    rw [Pwrite]
    exact opt
  have ve:V ⬝ᵥ raised=actualOuterNativePressureNormSquare γ Λ σ θ p:=by
    unfold raised V actualOuterNativePressureNormSquare
    rw [Matrix.mulVec_smul,smul_smul,dotProduct_smul,smul_dotProduct]
    ring
  have vp:0<1-actualOuterNativePressureNormSquare γ Λ σ θ p:=by
    rw [←ve]
    have h0:0<w^2:=sq_pos_of_pos oo.2.1
    exact (mul_pos_iff_of_pos_right h0).1 (by rw [oo.2.2.2];exact zero_lt_one)
  refine ⟨Pwrite,oo,mass,vp,?_⟩
  intro i
  have sqr:=Real.sqrt_pos.mpr vp
  have wread:w=(Real.sqrt (1-actualOuterNativePressureNormSquare γ Λ σ θ p))⁻¹:=by
    let c:=Real.sqrt (1-actualOuterNativePressureNormSquare γ Λ σ θ p)
    have c2:c^2=1-actualOuterNativePressureNormSquare γ Λ σ θ p:=Real.sq_sqrt vp.le
    have h:(c*w)^2=1:=by rw [mul_pow,c2,←ve,oo.2.2.2]
    have e:(c*w-1)*(c*w+1)=0:=by linear_combination h
    have I:c*w=1:=sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (add_pos (mul_pos sqr oo.2.1) zero_lt_one).ne')
    change w=c⁻¹
    rw [←one_div]
    exact (eq_div_iff sqr.ne').2 ((mul_comm _ _).trans I)
  have J0:T 0=1:=by simp [T,frameUnit]
  have Js(j:Ix3):T j.succ=0:=by simp [T,frameUnit,Fin.succ_ne_zero]
  have sharpInv:=horizontalSharp_scaled_inverse g T 1 A gu gs Ap.ne' qpos.ne'
  have rows:=norm_actual_rest_stationary_spatial_inverse_slots f γ θ fp.ne' (isUnit_iff_ne_zero.mpr γp.ne')
  have ispatial(j:Ix3): A*(B⁻¹) i.succ j.succ=f*(γ⁻¹) i j:=by
    have eq:=congrArg (fun M:R4=>M i.succ j.succ) sharpInv
    simp only [B,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,rankTerm_slot,Js,zero_mul,mul_zero,add_zero] at eq
    exact eq.trans (rows.1 i j)
  have itime:A*(B⁻¹) i.succ 0= -f*(∑j:Ix3,(γ⁻¹) i j*θ j):=by
    have eq:=congrArg (fun M:R4=>M i.succ 0) sharpInv
    simp only [B,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,rankTerm_slot,Js,zero_mul,mul_zero,add_zero] at eq
    exact eq.trans (rows.2 i)
  have vect:A*((∑j:Ix3,(B⁻¹) i.succ j.succ*p j)-(B⁻¹) i.succ 0)=f*(γ⁻¹ *ᵥ (p+θ)) i:=by
    rw [mul_sub,Finset.mul_sum,itime]
    simp_rw [←mul_assoc A,ispatial]
    simp only [Matrix.mulVec,dotProduct,Pi.add_apply,Fin.sum_univ_three]
    ring
  have vol:Real.sqrt (-B.det)=A^2*q⁻¹*f⁻¹*Real.sqrt γ.det:=by
    have E:-B.det=(A^2*q⁻¹)^2*(-g.det):=by
      change -(horizontalSharpMetric g T 1 A).det=_
      rw [horizontalSharp_actual_determinant g T 1 A gs qpos.ne',qid]
      ring
    rw [E,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr qp.le))]
    rw [show Real.sqrt (-g.det)=f⁻¹*Real.sqrt γ.det from norm_actual_rest_stationary_volume_exact f γ θ fp]
    ring
  have nr:N=a/(Real.sqrt P):=by
    have E:a=L^(1/3:ℝ)/L:=by
      change L^(-(2/3):ℝ)=_
      rw [show -(2/3:ℝ)=(1/3:ℝ)-1 by ring,Real.rpow_sub Lp,Real.rpow_one]
    change c30rScaledPhysicalLapse 0 L P=_
    norm_num [c30rScaledPhysicalLapse,E] <;> ring
  have pr:σ/Real.sqrt (1-actualOuterNativePressureNormSquare γ Λ σ θ p)=A/(q*Real.sqrt P):=by
    calc
      _=L*N:=by rw [div_eq_mul_inv,←wread,oo.2.2.1];dsimp only [σ];ring
      _=_:=by rw [nr];dsimp only [A,L];ring
  rw [stationaryGraphFlux_original_formula _ _ _ i Bn]
  change Real.sqrt (-B.det)*((∑j:Ix3,(B⁻¹) i.succ j.succ*p j)-(B⁻¹) i.succ 0)/Real.sqrt P=_
  rw [vol,show (∑j:Ix3,(B⁻¹) i.succ j.succ*p j)-(B⁻¹) i.succ 0=f*(γ⁻¹ *ᵥ (p+θ)) i/A
    from (eq_div_iff Ap.ne').2 ((mul_comm _ _).trans vect),actualOuterNativePressureRow,pr]
  field_simp [fp.ne',qp.ne',Ap.ne',(Real.sqrt_pos.mpr P0).ne'] <;> ring

#print axioms c30rTod5_the_actual_zero_sharp_graph_conormal_reads_its_own_unscaled_optical_pressure_and_density_rows
end
end EMClassification.Tod4

