import integration_tod3.SpinActualTheSameRawErnstSquareFourGenuineMaxwellRowsAndOneSmallTiltGiveTheFullUnscaledPhysicalTwoSignVectorRemainder
import integration_tod3.SpinActualTheOriginalCartesianGraphSlopePaysTheTrueNormalizedShiftSquareWithAnExtraPowerNeededByTheUnscaledBoundaryFlux
import integration_tod3.PairedFluxActualOuterSamePhysicalRadialLog

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8200000

theorem actual_spin_true_coordinate_scale_fractions_control_the_native_Maxwell_half_and_full_quadratic_prices
    (A q r:ℝ) (ap:1≤A) (qp:1≤q) (rp:0<r):
    let η:=40*A^2*q/r
    (5*A^2*q/r≤η) ∧ (9*A*q/r≤η) ∧ (9*A*q/r^2≤η^2) ∧ (2*A*q/r≤η):=by
  intro η
  have A0:0≤A:=zero_le_one.trans ap
  have q0:0≤q:=zero_le_one.trans qp
  have A2:A≤A^2:=by nlinarith only [mul_nonneg A0 (sub_nonneg.mpr ap)]
  have h40:9*A≤40*A^2:=by linarith only [A2,A0]
  have h2:2*A≤40*A^2:=by linarith only [A2,A0]
  have hq:1≤A*q:=by nlinarith only [mul_nonneg (sub_nonneg.mpr ap) q0,qp]
  have mid:9*A*q≤(40*A^2*q)^2:=by
    have a:9*A*q≤40*A^2*q:=mul_le_mul_of_nonneg_right h40 q0
    have b:1≤40*A^2*q:=by linarith only [a,hq]
    exact a.trans (by nlinarith only [mul_nonneg (show 0≤40*A^2*q by positivity) (sub_nonneg.mpr b)])
  refine ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg A] : 5*A^2≤40*A^2) q0) rp.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h40 q0) rp.le,?_,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 q0) rp.le⟩
  change _≤(40*A^2*q/r)^2
  rw [div_pow]
  exact div_le_div_of_nonneg_right mid (sq_nonneg _)

theorem actual_spin_the_true_ADM_Ernst_prices_and_the_original_weak_graph_tilt_imply_the_complete_native_unscaled_Maxwell_row_budget
    (h:SpatialCov2) (x:SpaceModel) (Er Φ:SpaceModel→ℂ) (β:ℂ) (S:ActualPairSlot) (E X:V3)
    (Λ:SpaceModel→ℝ) (A q:ℝ) (Ap:1≤A) (qp:1≤q) (xp:1≤‖x‖) (qr:q≤‖x‖) (logq:1+Real.log ‖x‖≤q)
    (hdet:IsUnit (h x).det) (sy:∀i j,h x i j=h x j i) (po:∀v:V3,v≠0→0<spinPhysicalQuadratic (h x) v)
    (inv:∀i j,|((‖x‖^2 • h x)⁻¹) i j|≤2)
    (priced:ActualOuterErnstFourRealPrices Er Φ β A x) :
    let r:=‖x‖
    let η:=40*A^2*q/r
    let P:=fun z=>(actualWeakErnstP Er z).re
    let b:=fun z=> -(actualWeakErnstP Er z).im
    let a:=fun z=>(actualWeakErnstC Er Φ z).re
    let j:=fun z=>(actualWeakErnstC Er Φ z).im
    let d:=fun f=>actualNativeFrameD h f x
    η≤1/2 → 1≤Λ x → r/2≤Λ x → Λ x≤S.n →
    S.p=P x → S.a=a x → S.j=j x →
    (fun y=>(Λ y)^2)=ᶠ[𝓝 x](fun y=>(P y)^2+(b y)^2+(a y)^2+(j y)^2-1) →
    DifferentiableAt ℝ Λ x → DifferentiableAt ℝ P x → DifferentiableAt ℝ b x → DifferentiableAt ℝ a x → DifferentiableAt ℝ j x →
    sq3 X-S.n^2= -((Λ x)^2) → sq3 (S.n⁻¹ • X)≤(5*A^2*q/r)^2 →
    (d P=S.n • E-cross3 X S.magnetic ∧ d b=(-S.n) • S.magnetic-cross3 X E ∧ d a=S.n • S.E₁-cross3 X S.B₁ ∧ d j=(-S.n) • S.B₁-cross3 X S.E₁) →
    ActualOriginalSmallTiltUnscaledMaxwellAt S E X (d Λ) (d P) (d b) (d a) (d j) (Λ x) (b x) η (18*A):=by
  intro r η P b a j d small high lower upper pp pa pj G dΛ dP db da dj shear tilt rows
  have r0:0<r:=zero_lt_one.trans_le xp
  have q0:0≤q:=zero_le_one.trans qp
  have A0:0≤A:=zero_le_one.trans Ap
  have n: r/2≤S.n:=lower.trans upper
  obtain ⟨_,bp,ap,jp,pr⟩:=priced
  have lt:0≤1+Real.log r:=by linarith only [Real.log_nonneg xp]
  have lq:1+Real.log r≤r:=logq.trans qr
  have aux:=actual_spin_true_coordinate_scale_fractions_control_the_native_Maxwell_half_and_full_quadratic_prices A q r Ap qp r0
  dsimp only at aux
  have radial (i:Ix3):|x i/r|≤1:=by
    rw [abs_div,abs_of_pos r0,div_le_one₀ r0]
    simpa only [←Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have normD (f:SpaceModel→ℝ) (v:ℝ) (v0:0≤v) (bnd:∀i,|graphDir (endUnitAxis i) f x|≤v):
      sq3 (S.n⁻¹ • d f)≤(9*v)^2:=actual_outer_same_frame_native_derivative_price h f x r S.n v r0 n v0 hdet sy po inv bnd
  have cP (i:Ix3):|graphDir (endUnitAxis i) P x|≤2*A:=by
    have u:|graphDir (endUnitAxis i) P x-x i/r|≤A*(1+Real.log r)/r:=(pr i).1
    have p0:=(abs_add_le (graphDir (endUnitAxis i) P x-x i/r) (x i/r))
    rw [sub_add_cancel] at p0
    have r1:A*(1+Real.log r)/r≤A:=(div_le_iff₀ r0).mpr (mul_le_mul_of_nonneg_left lq A0)
    linarith only [u,p0,r1,radial i,Ap]
  have nB:A*(1+Real.log r)/r≤A*q/r:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left logq A0) r0.le
  have nC:A*(1+Real.log r)/r^2≤A*q/r^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left logq A0) (sq_nonneg _)
  have eta0:0≤η:=by dsimp [η];positivity
  have c1:=normD b (A*q/r) (by positivity) (fun i=>((pr i).2.1).trans nB)
  have cb (f:SpaceModel→ℝ) (fc:∀i,|graphDir (endUnitAxis i) f x|≤A*(1+Real.log r)/r^2):sq3 (S.n⁻¹ • d f)≤η^4:=by
    have h1:=normD f (A*q/r^2) (by positivity) (fun i=>(fc i).trans nC)
    have eq:9*(A*q/r^2)≤η^2:=(show 9*(A*q/r^2)=9*A*q/r^2 by ring).trans_le aux.2.2.1
    exact h1.trans ((pow_le_pow_left₀ (by positivity) eq 2).trans_eq (by ring))
  have bq:|b x/S.m|≤2*A*q/r:=by
    rw [abs_div,abs_of_pos S.m_pos]
    apply (div_le_iff₀ S.m_pos).mpr
    have m:r/2≤S.m:=n.trans S.lapse_compare
    have c:|b x|≤A*q:=bp.trans (mul_le_mul_of_nonneg_left logq A0)
    calc _≤A*q:=c
         _=(2*A*q/r)*(r/2):=by field_simp
         _≤_:=mul_le_mul_of_nonneg_left m (by positivity)
  refine ⟨high,upper,⟨eta0,small⟩,?_,shear,?_,rows,tilt.trans (pow_le_pow_left₀ (by positivity) aux.1 2),?_,?_,cb a (fun i=>(pr i).2.2.1),cb j (fun i=>(pr i).2.2.2),?_,?_,bq.trans aux.2.2.2⟩
  · rw [pp,pa,pj];exact G.eq_of_nhds
  · rw [pp,pa,pj];exact actual_outer_same_lambda_square_true_frame_derivative h Λ P b a j x G dΛ dP db da dj
  · exact (normD P (2*A) (by positivity) cP).trans_eq (by ring)
  · apply c1.trans (pow_le_pow_left₀ (by positivity) _ 2)
    exact (show 9*(A*q/r)=9*A*q/r by ring).trans_le aux.2.1
  · rw [pa];exact ap.trans (by linarith only [A0])
  · rw [pj];exact jp.trans (by linarith only [A0])

#print axioms actual_spin_the_true_ADM_Ernst_prices_and_the_original_weak_graph_tilt_imply_the_complete_native_unscaled_Maxwell_row_budget
end
end EMClassification.Tod3.SpinEnd
