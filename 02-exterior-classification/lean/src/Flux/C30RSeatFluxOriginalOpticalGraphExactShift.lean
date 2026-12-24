import _native_ldh_flux_15.C30RSeatFluxOpticalRim
import _native_ldh_flux_15.C30RSeatFluxUnsignedTriad
import TOD2_FORWARD_KN_ACTUAL_ONE_INTRINSIC_RANK_PULL_OF_THE_ORIGINAL_METRIC_AND_THE_SAME_SECTION_CLOCK_READS_THE_WHOLE_TRANSFORMED_METRIC_IN_FOUR_REAL_DIRECTIONAL_COLUMNS_M82

/-! The finite-dimensional part of the original outgoing scalar flux.
The genuine rank transform does not change the unreduced Killing quotient.
In the original harmonic metric the changed Gauss frame reads the same
shift, and all optical graph slots follow from that shift, its true lapse
and the one physical covector slope bound. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd Recovery ChartCovariance
open EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem the_original_stationary_rank_transform_preserves_the_entire_unreduced_Killing_quotient_in_both_true_slots
    (B:ChartBilinear) (T:E) (dt:E→L[ℝ]ℝ) (d:ℝ)
    (sym:∀u v,B u v=B v u) (clock:dt T=1) (dn:d≠0) (qn:1+B T T≠0) (u v:E) :
    let G:=knActualOriginalSectionTransformedMetricCLM B T dt d
    G T T=B T T/d ∧ -(G T T)*G u v+G T u*G T v= -(B T T)*B u v+B T u*B T v := by
  intro G
  let w:=knActualOriginalSectionPrimitiveCLM B T dt d
  let R:=knActualOriginalSectionRankCLM T w d
  let a (x:E):ℝ:=d⁻¹*w x
  have wT:w T=1-d:=by
    change -(d/(1+B T T))*B T T+(1-d/(1+B T T))*dt T=1-d
    rw [clock]
    field_simp [qn] <;> ring
  have line (x:E):R x=x+a x • T:=rfl
  have time:R T=d⁻¹ • T:=by
    have ca:1+a T=d⁻¹:=by
      change 1+d⁻¹*w T=d⁻¹
      rw [wT]
      field_simp [dn] <;> ring
    calc
      R T=T+a T • T:=line T
      _=(1+a T) • T:=by rw [add_smul,one_smul]
      _=d⁻¹ • T:=by rw [ca]
  have TT:G T T=B T T/d:=by
    change d*B (R T) (R T)=_
    rw [time]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp [dn] <;> ring
  have mix (x:E):G T x=B T x+a x*B T T:=by
    change d*B (R T) (R x)=_
    rw [time,line x]
    simp only [map_add,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp [dn] <;> ring
  have xy:G u v=d*(B u v+a u*B T v+a v*B T u+a u*a v*B T T):=by
    change d*B (R u) (R v)=_
    rw [line u,line v]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,sym u T]
    ring
  refine ⟨TT,?_⟩
  rw [TT,xy,mix u,mix v]
  field_simp [dn] <;> ring

theorem the_same_original_Gauss_shift_in_the_true_harmonic_rechart_has_its_own_covector_and_squared_norm_without_any_orientation_assumption
    (h g J:SpinRealMatrix) (hs:∀i j,h i j=h j i) (hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v)
    (gs:∀i j,g i j=g j i) (gp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic g v)
    (pull:g=J.transpose*h*J) (x b X:V3) (dual:h *ᵥ x=b) (mark:X=actualSpinCoframe h *ᵥ x) :
    let U:=actualSpinCoframe h*J*actualSpinFrame g
    let x':=actualSpinFrame g *ᵥ (U.transpose *ᵥ X)
    J *ᵥ x'=x ∧ g *ᵥ x'=J.transpose *ᵥ b ∧
      actualSpinCoframe g *ᵥ x'=U.transpose *ᵥ X ∧ dot3 x' (g *ᵥ x')=dot3 x (h *ᵥ x) := by
  intro U x'
  obtain ⟨_,Uinv,legs⟩:=each_actual_unsigned_metric_transition_gives_its_canonical_two_sided_isometric_triad h g J hs hp gs gp pull
  change U*U.transpose=1 at Uinv
  change J*actualSpinFrame g=actualSpinFrame h*U at legs
  have old:actualSpinFrame h*actualSpinCoframe h=1:=(actual_spin_coframe_dual_exact h hs hp).2
  have new:actualSpinCoframe g*actualSpinFrame g=1:=(actual_spin_coframe_dual_exact g gs gp).1
  have read:J *ᵥ x'=x:=by
    calc
      _=(J*actualSpinFrame g) *ᵥ (U.transpose *ᵥ X):=by unfold x';rw [Matrix.mulVec_mulVec]
      _=((actualSpinFrame h*U)*U.transpose) *ᵥ X:=by rw [legs,Matrix.mulVec_mulVec]
      _=actualSpinFrame h *ᵥ X:=by rw [Matrix.mul_assoc,Uinv,Matrix.mul_one]
      _=x:=by rw [mark,Matrix.mulVec_mulVec,old,Matrix.one_mulVec]
  have pb:g *ᵥ x'=J.transpose *ᵥ b:=by
    calc
      _=(J.transpose*h*J) *ᵥ x':=by rw [pull]
      _=J.transpose *ᵥ (h *ᵥ (J *ᵥ x')):=by simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
      _=_:=by rw [read,dual]
  have pc:actualSpinCoframe g *ᵥ x'=U.transpose *ᵥ X:=by
    unfold x'
    rw [Matrix.mulVec_mulVec,new,Matrix.one_mulVec]
  refine ⟨read,pb,pc,?_⟩
  rw [pb,←dot_on_transposed_legs,read,dual]

theorem the_true_harmonic_shift_covector_and_lapse_produce_every_optical_graph_slot_from_only_the_actual_weak_slope_bound
    (γ h G:SpinRealMatrix) (L N A r:ℝ) (V x X:V3) (lp:0<L) (np:0<N)
    (quotient:γ=L^2 • G) (gram:∀i j,h i j=G i j-V i*V j)
    (dual:h *ᵥ x=(-L) • V) (length:dot3 x (h *ᵥ x)=N^2-L^2)
    (measure:X=actualSpinCoframe h *ᵥ x) (rate:∀i,|V i|≤A*r^(-(2:ℝ)+1/24)) :
    ActualGraphOnMeasuredOpticalMetric γ h L N X A r := by
  let w:=N/L
  let v:=(-L/N^2) • x
  have raw:dot3 x ((-L) • V)=N^2-L^2:=by rw [←dual];exact length
  have product:(-L)*dot3 V x=N^2-L^2:=by
    calc
      _=dot3 x ((-L) • V):=by simp [dot3,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] <;> ring
      _=_:=raw
  have cross:dot3 V x= -(N^2-L^2)/L:= (eq_div_iff lp.ne').2 (by linear_combination -product)
  have shape (i j:Ix3):G i j=h i j+V i*V j:=by linarith only [gram i j]
  have Gx (i:Ix3):(G *ᵥ x) i= -(N^2/L)*V i:=by
    calc
      _=(h *ᵥ x) i+V i*dot3 V x:=by
        simp [Matrix.mulVec,dotProduct,shape,dot3,Fin.sum_univ_three] <;> ring
      _= (-L)*V i+V i*dot3 V x:=by rw [dual] <;> rfl
      _=_:=by rw [cross];field_simp [lp.ne'] <;> ring
  have Gv:G *ᵥ v=V:=by
    unfold v
    rw [Matrix.mulVec_smul]
    funext i
    change (-L/N^2)*(G *ᵥ x) i=V i
    rw [Gx i]
    field_simp [lp.ne',np.ne'] <;> ring
  have shift:x=(-(L*w^2)) • v:=by
    funext i
    change x i= -(L*(N/L)^2)*((-L/N^2)*x i)
    field_simp [lp.ne',np.ne'] <;> ring
  have lapse:N=L*w:=by change N=L*(N/L);field_simp [lp.ne'] <;> ring
  have dv:dot3 V v=(-L/N^2)*dot3 V x:=by
    simp [v,dot3,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] <;> ring
  have balance:(1-dot3 V v)*w^2=1:=by
    rw [dv,cross]
    change (1-(-L/N^2)*(-(N^2-L^2)/L))*(N/L)^2=1
    field_simp [lp.ne',np.ne'] <;> ring
  exact ⟨⟨G,V,v,x,w,div_pos np lp,quotient,Gv,rate,gram,shift,lapse,balance,measure⟩⟩

#print axioms the_original_stationary_rank_transform_preserves_the_entire_unreduced_Killing_quotient_in_both_true_slots
#print axioms the_same_original_Gauss_shift_in_the_true_harmonic_rechart_has_its_own_covector_and_squared_norm_without_any_orientation_assumption
#print axioms the_true_harmonic_shift_covector_and_lapse_produce_every_optical_graph_slot_from_only_the_actual_weak_slope_bound
end
end EMClassification.Tod3.C30RSeatFlux
