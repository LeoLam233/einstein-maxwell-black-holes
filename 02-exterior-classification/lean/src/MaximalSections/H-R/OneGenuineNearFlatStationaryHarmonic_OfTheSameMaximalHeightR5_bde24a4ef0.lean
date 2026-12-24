import C30RTod5TheSameTrueClassicalStationaryGraphFamilyPaysItsInteriorFirstHolderJetWithoutAssumingAnyHessianR4
import C30RTod5TheSameTrueClassicalStationaryHeightHasTheLiteralNondivergenceEquationWithItsActualHorizontalMetricLoadR3
import C30RTod5TheGenuineNearFlatCartesianSlopeChamberPaysItsSymmetricPrincipalAndUniformPositiveEllipticity
import C30RTod5TheTrueHarmonicPressureFloorPlacesTheOldSlopeAndAllItsChordsInsideOneStrictlySubnullNativeMatrixChamberR3
import C30RTod5OneCompactConvexPhysicalPressureChamberBoundsTheSameFluxDerivativeAndItsTrueJointLipschitzRateR2
import C30RTod5TheActualCenteredOldStationaryEquationPaysBothLinearSmallHeightDerivativeRatesByUniformDriftFreeSchauder
import Mathlib.Analysis.Normed.Operator.Basic

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
universe u
local notation "V" => SpaceModel
local notation "Mat" => (Ix4→Ix4→ℝ)

/-- For one genuine, uniformly spacelike, stationary harmonic graph
family near the ADM flat matrix, small written height and small
metric jets give the two actual small centered height jets. The
first Hölder bound is obtained before the Hessian. There is no
extra Schauder input, Hessian bound or choice of a second graph. -/
theorem c30rTod5_the_same_genuine_stationary_harmonic_family_gets_its_true_small_centered_first_two_maximal_height_jets
    (J L P H D:ℝ)(J0:0≤J)(L0:0≤L)(P0:0<P)(H0:0≤H)(D0:0≤D):
    ∃ρ>0,∀ {I:Type u}(w:I→V→ℝ)(B:I→V→Mat)(d:I→ℝ),
      (∀a,0≤d a ∧ d a≤1) →
      (∀a,LipschitzWith ⟨L,L0⟩ (w a)) →
      (∀a,ContDiffOn ℝ ∞ (w a) (ball (0:V) 4)) →
      (∀a,ContDiffOn ℝ ∞ (B a) (ball (0:V) 4)) →
      (∀a x,x∈ball (0:V) 4→
        |w a x|≤H*d a ∧ Matrix.transpose (B a x)=B a x ∧
        ‖B a x-(fun i j:Ix4=>originalRestFlatMetric i j)‖≤ρ ∧ ‖fderiv ℝ (B a) x‖≤D*d a ∧
        ‖actualGraphSpatialLiftSlope (w a) x‖≤J ∧
        P≤c30rTod5OldStationaryMetricPressure (B a x,actualGraphSpatialLiftSlope (w a) x)) →
      (∀a x,x∈ball (0:V) 4→∀y∈ball (0:V) 4,
        ‖B a x-B a y‖≤(D*d a)*‖x-y‖ ∧
        ‖fderiv ℝ (B a) x-fderiv ℝ (B a) y‖≤(D*d a)*‖x-y‖) →
      (∀a x,x∈ball (0:V) 4→
        (∑i:Ix3,graphDir (endUnitAxis i)
          (fun y=>c30rTod5OldStationaryMetricFlux i (B a y,actualGraphSpatialLiftSlope (w a) y)) x)=0) →
      ∃C≥0,∀a,
        (∀i:Ix3,|graphDir (endUnitAxis i) (w a) 0|≤C*d a) ∧
        ∀i j:Ix3,|graphCoreHessian (w a) 0 i j|≤C*d a:=by
  obtain ⟨ρ,ρp,k,l,p₀,k0,kl,l1,p0,room⟩:=
    c30rTod5_the_same_old_pressure_and_cartesian_gradient_enter_one_common_convex_measured_metric_slope_chamber J P J0 P0
  refine ⟨ρ,ρp,?_⟩
  intro I w B d dB lip wS BS data BL pde
  let U:=ball (0:V) 4
  let V₀:=ball (0:V) (1/2)
  let O:Set (Mat×V):=c30rTod5OldStationaryMetricPressureDomain
  let K:Set (Mat×V):=closedBall (fun i j:Ix4=>originalRestFlatMetric i j) ρ ×ˢ closedBall (0:V) l
  let Φ:Ix3→Mat×V→ℝ:=c30rTod5OldStationaryMetricFlux
  let p:=fun a:I=>actualGraphSpatialLiftSlope (w a)
  have VU:V₀⊆U:=ball_subset_ball (by norm_num)
  have rr (B:Mat)(p:V)(z:(B,p)∈K):‖B-(fun i j:Ix4=>originalRestFlatMetric i j)‖≤ρ ∧ ‖p‖≤l:=by
    exact ⟨by simpa only [mem_closedBall,dist_eq_norm] using z.1,
      by simpa only [mem_closedBall,dist_zero_right] using z.2⟩
  have inside:K⊆O:=by
    intro z Z
    obtain ⟨m,n⟩:=rr z.1 z.2 Z
    obtain ⟨det,_,pressure,_⟩:=room z.1 m
    exact ⟨det.trans (by norm_num),p0.trans_le (pressure z.2 n).1⟩
  have Oread:=c30rTod5_the_actual_cartesian_stationary_flux_has_one_open_smooth_metric_pressure_domain
  have Oo:IsOpen O:=Oread.1
  have FS(i:Ix3):ContDiffOn ℝ ∞ (Φ i) O:=Oread.2.2 i
  have Kc:IsCompact K:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have Kv:Convex ℝ K:=(convex_closedBall _ _).prod (convex_closedBall _ _)
  obtain ⟨M,M0,FM,FL⟩:=
    c30rTod5_the_same_smooth_flux_family_on_its_compact_convex_domain_has_one_joint_derivative_bound_and_lipschitz_constant O K Oo Kc Kv inside Φ FS
  have metricRoom (a:I)(x:V)(X:x∈U)(z:V)(Z:‖z‖≤l):(B a x,z)∈K:=by
    exact ⟨by simpa only [mem_closedBall,dist_eq_norm] using (data a x X).2.2.1,
      by simpa only [mem_closedBall,dist_zero_right] using Z⟩
  have slope (a:I)(x:V)(X:x∈U):‖p a x‖≤l:=by
    have D₁:=data a x X
    have z:=room (B a x) D₁.2.2.1
    exact ((z.2.1) (p a x) D₁.2.2.2.2.1 D₁.2.2.2.2.2).trans kl.le
  have actual (a:I)(x:V)(X:x∈U)(z:V)(Z:‖z‖≤l):=
    let D₁:=data a x X
    let r:=room (B a x) D₁.2.2.1
    c30rTod5_the_same_native_stationary_metric_slope_symbol_is_symmetric_and_uniformly_elliptic_in_its_true_outer_chamber
      (B a x) z D₁.2.1 r.1 (p0.trans_le ((r.2.2.1) z Z).1) ((r.2.2.1) z Z).2 r.2.2.2
  have BD(a:I)(x:V)(X:x∈U):‖fderiv ℝ (B a) x‖≤D:=
    ((data a x X).2.2.2.1).trans (mul_le_of_le_one_right D0 (dB a).2)
  obtain ⟨α,C,Cα,C1,C0,holder⟩:=
    c30rTod5_a_family_of_the_same_true_stationary_cartesian_pressure_equations_controls_their_first_Holder_jets_from_only_one_convex_slope_chamber
      w B Φ O K Oo inside FS ⟨L,L0⟩ lip l M D (1/8) M0 D0 (by norm_num)
      wS BS BD slope (fun a x p X Y=>metricRoom a x X p Y) FM
      (fun a x p X Y v=>(actual a x X p Y).2 v) pde
  let A:=fun a:I=>c30rTod5CartesianComposedSlopeMatrix Φ (B a) (p a)
  let f:=fun a:I=>c30rTod5CartesianComposedHorizontalLoad Φ (B a) (p a)
  let PA:=M*(1+2*D+3*C)
  let PS:=3*M*D*(3+2*D+3*C)
  have PA0:0≤PA:=by dsimp [PA];positivity
  have PS0:0≤PS:=by dsimp [PS];positivity
  have Hess:=c30rTod5_the_same_actual_cartesian_graph_gets_both_centered_first_and_second_jet_rates_from_its_own_small_height_and_load
    α (1/8) PA Cα C1 (by norm_num) PA0
  obtain ⟨N,N0,Nr⟩:=Hess
  refine ⟨N*(H+PS),by positivity,fun a=>?_⟩
  have hp (i:Ix3):ActualGraphLocalScalarHolderBound V₀ α C (fun x=>p a x i):=by
    have e:(fun x:V=>p a x i)=graphDir (endUnitAxis i) (w a):=by
      funext x
      exact actualGraph_same_regraph_actual_slope_in_Appendix_axis (w a) x i
    rw [e]
    exact holder a i
  have rd (x:V)(X:x∈V₀)(y:V)(Y:y∈V₀):‖x-y‖≤2*‖x-y‖^α:=by
    have Xb:‖x‖<(1/2:ℝ):=by simpa only [V₀,mem_ball,dist_zero_right] using X
    have Yb:‖y‖<(1/2:ℝ):=by simpa only [V₀,mem_ball,dist_zero_right] using Y
    have h:‖x-y‖≤1:=(norm_sub_le x y).trans (by linarith only [Xb,Yb])
    by_cases Xy:x=y
    · rw [Xy,sub_self,norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (show (0:ℝ)≤0 from le_rfl) α)
    · have q:=Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (sub_ne_zero.mpr Xy)) h C1.le
      rw [Real.rpow_one] at q
      linarith only [q,Real.rpow_nonneg (norm_nonneg (x-y)) α]
  obtain ⟨AH,FH⟩:=
    c30rTod5_the_real_frozen_cartesian_stationary_flux_symbol_is_Holder_and_its_horizontal_load_is_small_using_only_the_same_first_graph_jet
      Φ (B a) (p a) V₀ K α C M (D*d a) C0 M0 (mul_nonneg D0 (dB a).1)
      (fun x X=>metricRoom a x (VU X) _ (slope a x (VU X))) hp rd FM FL
      (fun x X=>(data a x (VU X)).2.2.2.1)
      (fun x X y Y=>(BL a x (VU X) y (VU Y)).1)
      (fun x X y Y=>(BL a x (VU X) y (VU Y)).2)
  have Da:D*d a≤D:=mul_le_of_le_one_right D0 (dB a).2
  have ab:M*(1+2*(D*d a)+3*C)≤PA:=by
    dsimp [PA]
    exact mul_le_mul_of_nonneg_left (by linarith only [Da]) M0
  have fb:3*M*(D*d a)*(3+2*(D*d a)+3*C)≤PS*d a:=by
    calc
      _≤3*M*(D*d a)*(3+2*D+3*C):=
        mul_le_mul_of_nonneg_left (by linarith only [Da])
          (mul_nonneg (mul_nonneg (by norm_num) M0) (mul_nonneg D0 (dB a).1))
      _=_:=by dsimp [PS];ring
  have HA (i j:Ix3):ActualGraphLocalScalarHolderBound V₀ α PA (fun x=>A a x i j):=
    actualGraph_Holder_local_mono_constant V₀ α _ PA ab _ (AH i j)
  have HF:ActualGraphLocalScalarHolderBound V₀ α (PS*d a) (f a):=
    actualGraph_Holder_local_mono_constant V₀ α _ _ fb _ FH
  have ac (x:V)(X:x∈V₀):=actual a x (VU X) (p a x) (slope a x (VU X))
  have e:EqOn (actualNewtonMatrixContraction (A a) (graphCoreHessian (w a))) (f a) V₀:=by
    intro x X
    have Ux:x∈U:=VU X
    exact c30rTod5_the_true_cartesian_graph_equation_is_its_own_nondivergence_operator_with_the_literal_horizontal_metric_load
      (B a) Φ (w a) x (((BS a).contDiffAt (isOpen_ball.mem_nhds Ux)).differentiableAt (by simp))
      (((wS a).of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds Ux))
      (fun i=>((FS i).contDiffAt (Oo.mem_nhds (inside (metricRoom a x Ux _ (slope a x Ux))))).differentiableAt (by simp))
      (pde a x Ux)
  have ell (x:V)(X:x∈V₀)(v:V):
      (1/8:ℝ)*‖v‖^2≤spinPhysicalQuadratic (A a x) (fun i=>v i):=by
    have h:=(ac x X).2 v
    change (1/8:ℝ)*‖v‖^2≤∑i:Ix3,(∑j:Ix3,A a x i j*v j)*v i at h
    refine h.trans_eq ?_
    unfold spinPhysicalQuadratic
    refine Finset.sum_congr rfl (fun i _=>?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _=>by ring)
  have small:=Nr (w a) (f a) (A a) (H*d a) (PS*d a)
      (mul_nonneg H0 (dB a).1) (mul_nonneg PS0 (dB a).1)
      ((wS a).mono (ball_subset_ball (by norm_num))) (fun x X=>(data a x (VU X)).1)
      HF HA (fun x X=> (ac x X).1) ell e
  have price:N*(H*d a+PS*d a)=(N*(H+PS))*d a:=by ring
  simpa only [price] using small

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_genuine_stationary_harmonic_family_gets_its_true_small_centered_first_two_maximal_height_jets
