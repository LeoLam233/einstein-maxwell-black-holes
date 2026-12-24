import _native_ldh_flux_15.C30RSeatFluxOpticalRim
import integration_tod3.SpinActualNativeConformalFrame

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry
open Tod3.C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem c30rTod5_two_true_rank_one_outer_covectors_reading_the_same_optical_Gram_are_equal_up_to_one_real_hand
    (V W:V3)(gg:∀i j,V i*V j=W i*W j):V=W ∨ V=(-1:ℝ) • W:=by
  classical
  by_cases wz:W=0
  · left
    funext i
    have v:=gg i i
    rw [wz] at v
    change V i*V i=0*0 at v
    have h:V i=0:=by rcases mul_eq_zero.mp (v.trans (zero_mul 0)) with p|p <;> exact p
    have wi:W i=0:=congrFun wz i
    exact h.trans wi.symm
  obtain ⟨j,hj⟩ : ∃j:Ix3,W j≠0:=by
    by_contra h
    push_neg at h
    exact wz (funext h)
  have eq:(V j-W j)*(V j+W j)=0:=by nlinarith only [gg j j]
  rcases mul_eq_zero.mp eq with P|P
  · left
    funext i
    apply mul_right_cancel₀ hj
    simpa only [sub_eq_zero.mp P] using gg i j
  · right
    funext i
    have p:V j= -(W j):=eq_neg_of_add_eq_zero_left P
    change V i=(-1:ℝ)*W i
    apply mul_right_cancel₀ hj
    have Q:=gg i j
    rw [p] at Q
    linarith only [Q]

theorem c30rTod5_the_actual_rank_shift_and_its_physical_lapse_keep_the_same_harmonic_conormal_in_either_handed_reader
    (γ h:SpinRealMatrix)(l N A r:ℝ)(X W:V3)(lp:0<l)
    (sy:∀i j,h i j=h j i)
    (po:∀v:V3,v≠0→0<spinPhysicalQuadratic h v)
    (raw:ActualGraphOnMeasuredOpticalMetric γ h l N X A r)
    (read:∀i j,l^2*h i j=γ i j-l^2*W i*W j):
    let Z:=(actualSpinFrame h).transpose *ᵥ W
    let a:=(Real.sqrt (1+sq3 Z))⁻¹
    0<N ∧ N=l*Real.sqrt (1+sq3 Z) ∧ a=l/N ∧
    ∀ε:ℝ,ε=1 ∨ ε= -1→
      N⁻¹ • (ε • X)=a • Z ∨ N⁻¹ • (ε • X)=(-a) • Z:=by
  intro Z a
  obtain ⟨G,V,v,x,w,wp,quotient,raised,vbound,metric,shift,lapse,pressure,native⟩:=raw.chart
  have np:0<N:=lapse ▸ mul_pos lp wp
  have VV(i j:Ix3):V i*V j=W i*W j:=by
    have q:γ i j=l^2*G i j:=congrArg (fun g:SpinRealMatrix=>g i j) quotient
    apply mul_left_cancel₀ (pow_ne_zero 2 lp.ne')
    have rr:=read i j
    rw [metric i j,q] at rr
    linarith only [rr,show l^2*(G i j-V i*V j)=l^2*G i j-l^2*(V i*V j) by ring,
      show l^2*W i*W j=l^2*(W i*W j) by ring]
  have pv:h *ᵥ v=(1-dot3 V v) • V:=by
    funext i
    have hi:=congrArg (fun u:V3=>u i) raised
    change (∑j:Ix3,G i j*v j)=V i at hi
    change (∑j:Ix3,h i j*v j)=(1-dot3 V v)*V i
    simp only [metric,sub_mul,Finset.sum_sub_distrib]
    rw [hi]
    simp only [dot3,Fin.sum_univ_three]
    ring
  have hd:h *ᵥ x=(-l) • V:=by
    rw [shift,Matrix.mulVec_smul,pv,smul_smul]
    have H:-(l*w^2)*(1-dot3 V v)= -l:=by
      calc
        _= -l*((1-dot3 V v)*w^2):=by ring
        _= -l:=by rw [pressure,mul_one]
    rw [H]
  let C:=actualSpinCoframe h
  let F:=actualSpinFrame h
  have iC:C*F=1:=(actual_spin_coframe_dual_exact h sy po).1
  have hh:C.transpose*C=h:=(actual_spin_coframe_gram_positive h sy po).1
  have ix:F.transpose*C.transpose=1:=by
    rw [←Matrix.transpose_mul,iC,Matrix.transpose_one]
  have Xread:X=(-l) • (F.transpose *ᵥ V):=by
    calc
      X=F.transpose *ᵥ (h *ᵥ x):=by
        rw [Matrix.mulVec_mulVec,←hh,←Matrix.mul_assoc,ix,Matrix.one_mul]
        exact native
      _=_:=by rw [hd,Matrix.mulVec_smul]
  have two:X=(-l) • Z ∨ X=l • Z:=by
    rcases c30rTod5_two_true_rank_one_outer_covectors_reading_the_same_optical_Gram_are_equal_up_to_one_real_hand V W VV with hV|hV
    · exact Or.inl (by rw [Xread,hV])
    · right
      rw [Xread,hV,Matrix.mulVec_smul,smul_smul]
      simp [Z,F]
  have normX:sq3 X=l^2*sq3 Z:=by
    rcases two with hX|hX
    · rw [hX,actual_outer_sq3_scale,neg_sq]
    · rw [hX,actual_outer_sq3_scale]
  have normN:=actual_optical_graph_itself_pays_the_Killing_clock_relation γ h l N X A r lp sy po raw
  have pp:0<1+sq3 Z:=lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (norm_sq3_nonneg _))
  have sp:0<Real.sqrt (1+sq3 Z):=Real.sqrt_pos.mpr pp
  have ns:N=l*Real.sqrt (1+sq3 Z):=by
    have sq:N^2=(l*Real.sqrt (1+sq3 Z))^2:=by
      rw [mul_pow,Real.sq_sqrt pp.le]
      nlinarith only [normN,normX]
    have E:(N-l*Real.sqrt (1+sq3 Z))*(N+l*Real.sqrt (1+sq3 Z))=0:=by nlinarith only [sq]
    have nz:0<N+l*Real.sqrt (1+sq3 Z):=add_pos np (mul_pos lp sp)
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right nz.ne')
  have na:a=l/N:=by
    change (Real.sqrt (1+sq3 Z))⁻¹=l/N
    rw [ns]
    field_simp [lp.ne',sp.ne']
  refine ⟨np,ns,na,fun ε he=>?_⟩
  have eq:N⁻¹*l=a:=by rw [na,div_eq_mul_inv,mul_comm]
  rcases he with e|e <;> rcases two with z|z <;>
    simp only [e,z,one_smul,smul_smul,mul_neg,mul_one,one_mul,neg_mul,neg_neg,eq,true_or,or_true]

#print axioms c30rTod5_two_true_rank_one_outer_covectors_reading_the_same_optical_Gram_are_equal_up_to_one_real_hand
#print axioms c30rTod5_the_actual_rank_shift_and_its_physical_lapse_keep_the_same_harmonic_conormal_in_either_handed_reader
end
end EMClassification.Tod4
