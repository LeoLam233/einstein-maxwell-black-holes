import C30RSeatSpin.OriginalADMRayDrift
import C30RSeatSpin.OriginalADMGrowth
import _native_ldh_flux_15.C30RSeatFluxRadialBudget
import _native_ldh_flux_15.C30RSeatFluxTrueGraphMetric

/-! The signed Maxwell lapse remainder is evaluated against the moving
orthonormal coframe of the actual (unscaled) graph. The graph-velocity
term in its radial metric square is a genuine nonpositive rank-one loss. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

theorem real_radial_speed_of_a_rank_one_graph (γ h:SpinRealMatrix) (V v:V3) (L B r:ℝ)
    (lp:0<L) (bn:0≤B) (rn:0≤r) (rad:r≤B*L) (slots:∀i j,|γ i j|≤2)
    (dir:∀i,|v i|≤r) (row:∀i j,L^2*h i j=γ i j-L^2*V i*V j)
    (sy:∀i j,h i j=h j i) (po:∀u:V3,u≠0→0<spinPhysicalQuadratic h u):
    ∀i:Ix3,|((actualSpinCoframe h).mulVec v) i|≤5*B:=by
  let m:SpinRealMatrix:=fun i j=>L^2*V i*V j
  have mats:(L^2) • h=γ-m:=by
    ext i j
    exact row i j
  have qso:L^2*spinPhysicalQuadratic h v=spinPhysicalQuadratic γ v-L^2*(dot3 V v)^2:=by
    calc _=spinPhysicalQuadratic (L^2 • h) v:=by
           unfold spinPhysicalQuadratic
           simp only [Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three]
           ring
         _=spinPhysicalQuadratic γ v-L^2*(dot3 V v)^2:=by
           rw [mats]
           unfold spinPhysicalQuadratic dot3
           have get (i j:Ix3):(γ-m) i j=γ i j-L^2*V i*V j:=rfl
           simp only [Fin.sum_univ_three,get]
           ring
  have phys:=actual_spin_physical_frame_norm_same_metric h v sy po
  have ub:spinPhysicalQuadratic γ v≤18*r^2:=(le_abs_self _).trans
    ((actual_spin_outer_bounded_cartesian_physical_quadratic γ v 2 r (by norm_num) rn slots dir).trans_eq (by ring))
  have rr:r^2≤(B*L)^2:=pow_le_pow_left₀ rn rad 2
  have idx:spinPhysicalQuadratic h v≤18*B^2:=by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos lp)).mp
    rw [qso]
    nlinarith only [ub,rr,mul_nonneg (sq_nonneg L) (sq_nonneg (dot3 V v))]
  intro i
  have comp:=actual_outer_sq3_component_le ((actualSpinCoframe h).mulVec v) i
  rw [phys] at comp
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith only [comp,idx,sq_nonneg B]

theorem original_signed_Maxwell_projection_differs_from_the_true_log_lapse_derivative_by_its_squared_tilt
    (h:SpatialCov2) (L:SpaceModel→ℝ) (y:SpaceModel) (S:ActualPairSlot) (E X dp db da dj:V3)
    (b η H sign T:ℝ) (hh:1≤H) (sg:|sign|≤1) (tn:0≤T)
    (sy:∀i j,h y i j=h y j i) (po:∀v:V3,v≠0→0<spinPhysicalQuadratic (h y) v)
    (ld:DifferentiableAt ℝ L y)
    (reg:PhysicalPotGradSmallTiltAt S E X (actualNativeFrameD h L y) dp db da dj (L y) b η H)
    (rad:∀i:Ix3,|((actualSpinCoframe (h y)).mulVec y.ofLp) i|≤T):
    let D:=EStar S E b-(sign/2) • cross3 X S.c
    let W:=(actualSpinCoframe (h y)).mulVec y.ofLp
    |dot3 D W-fderiv ℝ (Real.log ∘ L) y y|≤
      3*T*(100*H*η^2+4*H*(2*H^2+1)/(L y)^2):=by
  intro D W
  have lp:0<L y:=zero_lt_one.trans_le reg.high
  let d:=actualNativeFrameD h L y
  let P:=(L y)⁻¹ • d
  let B:=100*H*η^2+4*H*(2*H^2+1)/(L y)^2
  have lp':HasFDerivAt (Real.log ∘ L) ((L y)⁻¹ • fderiv ℝ L y) y:=
    (Real.hasDerivAt_log lp.ne').comp_hasFDerivAt _ ld.hasFDerivAt
  have read:dot3 P W=fderiv ℝ (Real.log ∘ L) y y:=by
    have w:=actual_spin_radial_native_normalized_same_cartesian h L y y 1 (L y) sy po
    rw [one_smul,←actual_spin_directional_from_true_cartesian_axes L y y,one_div] at w
    rw [lp'.fderiv]
    exact w
  have raw:=either_signed_true_field_has_an_explicit_radially_integrable_lapse_error S E X d dp db da dj (L y) b η H sign hh sg reg
  have axis (i:Ix3):|D i-P i|≤B:=by
    have same:D i-P i=((L y)*D i-d i)/(L y):=by
      change D i-(L y)⁻¹*d i=_
      field_simp
    rw [same,abs_div,abs_of_pos lp]
    refine (div_le_div_of_nonneg_right (raw i) lp.le).trans_eq ?_
    unfold B
    field_simp <;> ring
  rw [←read]
  have eq:dot3 D W-dot3 P W=∑i:Ix3,(D i-P i)*W i:=by
    simp only [dot3,Fin.sum_univ_three]
    ring
  rw [eq]
  calc _≤∑i:Ix3,|(D i-P i)*W i|:=Finset.abs_sum_le_sum_abs _ _
       _≤∑_i:Ix3,B*T:=by
         apply Finset.sum_le_sum
         intro i _
         rw [abs_mul]
         exact mul_le_mul (axis i) (rad i) (abs_nonneg _) ((abs_nonneg _).trans (axis i))
       _=3*T*B:=by simp [nsmul_eq_mul];ring

#print axioms real_radial_speed_of_a_rank_one_graph
#print axioms original_signed_Maxwell_projection_differs_from_the_true_log_lapse_derivative_by_its_squared_tilt
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin