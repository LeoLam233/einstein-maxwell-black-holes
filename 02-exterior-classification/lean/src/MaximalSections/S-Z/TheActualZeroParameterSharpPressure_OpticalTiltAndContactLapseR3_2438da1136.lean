import TOD4_TOD5_GRAPH_ACTUAL_COMPARISON_CLOCK_PRESSURE_READS_THE_SAME_RANK_FAMILY_AND_ACTUAL_TILTED_SHIFT_R4
import C30RSeatHorizontalContactPressure

namespace EMClassification.Tod4
open Matrix
open Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

/-- In the original harmonic graph's actual time-sheared metric,
the genuine (s=0) pressure, physical contact lapse, and optical
tilt contain the same quadratic form. The normalization of the
compact continuation (`L^(-2/3)`) has not been omitted. No decay
or derivative of the same graph is assumed in this identity. -/
theorem c30rTod5_the_actual_zero_parameter_sharp_contact_pressure_is_the_same_optical_tilt_balance
    (f d:ℝ)(γ:Matrix Ix3 Ix3 ℝ)(z:Ix3→ℝ)
    (fp:0<f)(f1:f<1)(dp:0<d)(γu:IsUnit γ.det):
    let g:=normRestStationaryCovariant f γ z
    let q:=1-f
    let L:=d/q
    let Λ:=Real.sqrt (f/d)
    let a:=L^(-(2/3):ℝ)
    let B:=horizontalSharpMetric g (frameUnit 0) 1 (a*d)
    let P:= -(B⁻¹) 0 0
    let N:=c30rScaledPhysicalLapse 0 L P
    let G:=(Λ^2)⁻¹ • γ
    let V:=(Λ*L) • z
    let raised:=(Λ^2) • (γ⁻¹ *ᵥ V)
    let w:=N/Λ
    IsUnit g.det→g.transpose=g→
    0<P→
    (1-V ⬝ᵥ raised)=(a*L^2*Λ^2)*P ∧
    (G *ᵥ raised=V ∧ 0<w ∧ N=Λ*w ∧ (1-V ⬝ᵥ raised)*w^2=1) ∧
    c30rLocalMassRead 0 L=(1-f)/(2*d):=by
  intro g q L Λ a B P N G V raised w gu gs P0
  have qp:0<q:=sub_pos.mpr f1
  have Lp:0<L:=div_pos dp qp
  have lp:0<Λ:=Real.sqrt_pos.mpr (div_pos fp dp)
  have ls:Λ^2=f/d:=Real.sq_sqrt (div_nonneg fp.le dp.le)
  have ap:0<a:=Real.rpow_pos_of_pos Lp _
  have hq:sharpQ 1 f=q:=by change 1-(1:ℝ)*f=1-f;ring
  have ps: (a*d)*P=(q^2-(∑ i:Ix3,∑j:Ix3,f^2*(γ⁻¹) i j*z i*z j))/f:=by
    have h:=actualGraph_same_rank_family_comparison_clock_pressure_reads_true_adapted_shift
      f 1 (a*d) γ z fp.ne' (mul_ne_zero ap.ne' dp.ne') γu (hq.trans_ne qp.ne') gu gs
    rw [hq] at h
    simpa only [P,B,neg_mul,mul_neg] using h
  let Q:=z ⬝ᵥ (γ⁻¹ *ᵥ z)
  have sum:(∑ i:Ix3,∑j:Ix3,f^2*(γ⁻¹) i j*z i*z j)=f^2*Q:=by
    simp only [Q,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    ring
  rw [sum] at ps
  have vee:V ⬝ᵥ raised=Λ^4*L^2*Q:=by
    dsimp only [V,raised,Q]
    rw [Matrix.mulVec_smul,smul_smul,dotProduct_smul,smul_dotProduct]
    ring
  have id:1-V ⬝ᵥ raised=(a*L^2*Λ^2)*P:=by
    have coeff₁:Λ^4*L^2=f^2/q^2:=by
      rw [show Λ^4=(Λ^2)^2 by ring,ls]
      dsimp only [L]
      field_simp [dp.ne',qp.ne'] <;> ring
    have coeff₂:a*L^2*Λ^2=(f/q^2)*(a*d):=by
      rw [ls]
      dsimp only [L]
      field_simp [dp.ne',qp.ne'] <;> ring
    rw [vee,coeff₁,coeff₂,mul_assoc,ps]
    field_simp [fp.ne',qp.ne'] <;> ring
  have ra:G *ᵥ raised=V:=by
    dsimp only [G,raised]
    rw [Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ lp.ne'),one_smul,
      Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ γu,Matrix.one_mulVec]
  have kr:Real.sqrt P>0:=Real.sqrt_pos.mpr P0
  have n:N=a/(Real.sqrt P):=by
    have power:a=L^(1/3:ℝ)/L:=by
      change L^(-(2/3):ℝ)=_
      rw [show -(2/3:ℝ)=(1/3:ℝ)-1 by ring,Real.rpow_sub Lp,Real.rpow_one]
    dsimp only [N,c30rScaledPhysicalLapse]
    norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,Real.sqrt_one,one_mul]
    rw [power]
    ring
  have wp:0<w:=div_pos (n.symm ▸ div_pos ap kr) lp
  have wN:N=Λ*w:=by dsimp only [w];field_simp [lp.ne']
  have a3:a^3*L^2=1:=by
    change (L^(-(2/3):ℝ))^3*L^2=1
    rw [←Real.rpow_natCast (L^(-(2/3):ℝ)) 3,←Real.rpow_mul Lp.le,←Real.rpow_natCast L 2,
      ←Real.rpow_add Lp]
    norm_num
  have w2:w^2=a^2/(P*Λ^2):=by
    dsimp only [w]
    rw [n,div_div,div_pow,mul_pow,Real.sq_sqrt P0.le]
  have bal:(1-V ⬝ᵥ raised)*w^2=1:=by
    rw [id,w2]
    calc
      _=a^3*L^2:=by field_simp [P0.ne',lp.ne'] <;> ring
      _=1:=a3
  have mass:c30rLocalMassRead 0 L=(1-f)/(2*d):=by
    change (1+(0:ℝ))^2/(2*L)=q/(2*d)
    dsimp only [L]
    field_simp [dp.ne',qp.ne'] <;> ring
  exact ⟨id,⟨ra,wp,wN,bal⟩,mass⟩

#print axioms c30rTod5_the_actual_zero_parameter_sharp_contact_pressure_is_the_same_optical_tilt_balance
end
end EMClassification.Tod4

