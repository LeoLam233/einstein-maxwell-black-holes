import C30RSeatEndsTheActualInstalledExtremeCapInItsSignedSwitchUsesTheTwoPhysicalTimeAndRadiusScalesAndCancelsTheOriginalRapidAngularLabelAtEveryTimeR2
import C30RSeatEndsTheRealAngularColumnsOfEitherSignedExtremeCapTransportItsActualIntrinsicScreenAndItsOriginalRotatingVectorThroughTheTrueStationaryTimeMapR3
import C30RSeatEndsTheAngularAreaAndTrueHorizontalNormalDensityOfAllCanonicalErnstParametersBelongToTheExactFourMetricInTheActualOriginalDegenerateCorotatingEventR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ContinuousLinearMap Matrix Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M U C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
variable {H:ClassificationInput (M:=M) (S:=U)}{K:Set (C30RBase H)}{d:K→ℝ}{T I:Type*}[Fintype I]
variable {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
variable {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S:Set ℝ}

private theorem actualPulledCapSlot
  (h:E→E)(G:E→Matrix Ix4 Ix4 ℝ)(z:E)(dh:DifferentiableAt ℝ h z)(i j:Ix4):
  actualCoordinatePull h G z i j=actualFillingPair4 (G (h z)) (fderiv ℝ h z (eAxis j)) (fderiv ℝ h z (eAxis i)):=by
  simp only [actualCoordinatePull,Matrix.mul_apply,Matrix.transpose_apply,actualFillingPair4,Finset.sum_mul,actual_axis_jacobian h z dh]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- Exact cap side in the freely evaluated physical small-ratio coordinates.
All frame columns are derived here from the actual signed inverse. The only
angular data are the native screen, its Killing invariance, the transported
rotating vector, and the same seed's actual pointwise reads in the two
physical angle charts. There is no C¹ comparison or bounded long-time
coordinate derivative among the hypotheses. -/
theorem the_physical_cap_side_of_the_actual_installed_double_in_its_true_signed_inverse_coordinates_is_exactly_the_stationary_limit_of_the_original_degenerate_end
  (F:C30RTod5OriginalAngularCapSeed R S)(j:T)(s:ℝ)(sS:s∈S)
  (kind:F.kind (R.label j)=.degenerate)
  (σ side gap ε:ℝ)(sg:σ^2=1)(ss:side^2=1)(gp:0<gap)(ep:0<ε)
  (gunit:F.gapUnits (R.label j)=gap)(tunit:F.timeUnits (R.label j)=1)
  (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×C=>P.eval t.1 t.2))
  (θ:OpenPartialHomeomorph C Ω)(forward:ContMDiffOn PC PC ∞ θ θ.source)(back:ContMDiffOn PC PC ∞ θ.symm θ.target)
  (i:C)(G:∀x:C,TangentSpace PC x→TangentSpace PC x→ℝ)(rot:∀x:C,TangentSpace PC x)(Γ:C→ℝ)
  (isom:∀t x u v,G (P.eval t x) (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=G x u v)
  (rotates:∀t x,mfderiv PC PC (P.eval t) x (rot x)=rot (P.eval t x))
  (z:E):
  let c:=chartAt Ω i
  let a:=c30rTod5CanonicalTravelSlots z
  let β:=a.2.2
  let x:=c.symm β
  let q:=-a.1/ε
  let y:=P.eval q x
  let h:=actualChargedExtremeSignedSwitchInverse L σ side gap ε P θ i
  let Z:=(actualAxisRepack (h z)).2
  let η:=(L.symm Z).2
  let cap:=fun t:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack t).2
  β∈c.target→y∈θ.source→0<a.2.1→
  Z∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target→
  c30rTod5PhysicalSignedEndRadius (F.scale (R.label j)) ((L.symm Z).1/gap)=ε*a.2.1→
  F.Γ j (s,η)=Γ x→
  (∀v w:Ω,F.γ j (s,η) v w=G y (mfderiv PC PC θ.symm (θ y) v) (mfderiv PC PC θ.symm (θ y) w))→
  F.Y j (s,η)=σ • deriv (fun t:ℝ=>θ (P.eval t y)) 0→
  F.W j (s,η)=σ • mfderiv PC PC θ y (rot y)→
  ∀(g:Ω→L[ℝ]Ω→L[ℝ]ℝ), (∀v w,g v w=G x (mfderiv PC PC c.symm β v) (mfderiv PC PC c.symm β w))→
   (∀v w,g v w=g w v)→∀b k:Ix4,
  actualCoordinatePull h cap z b k=
     actualNHDegenerateStaticTimeModel g (Γ x) a.2.1 (mfderiv PC PC c x (rot x))
       (originalLinearPhaseReading (eAxis b)) (originalLinearPhaseReading (eAxis k)):=by
  intro c a β x q y h Z η cap cb yt up live radius normal scr Yt Wt g gram sym b k
  let R₀:=c30rTod5CanonicalTravelSlots
  let J:=fderiv ℝ (fun v:Ω=>θ (P.eval q (c.symm v))) β
  let Y:=deriv (fun t:ℝ=>θ (P.eval t y)) 0
  let w:=mfderiv PC PC c x (rot x)
  let w':=mfderiv PC PC θ y (rot y)
  have cur:=the_actual_chart_derivative_on_the_extreme_cap_transports_its_own_stationary_screen_and_spatial_rotation_at_every_old_time
     P flow c θ (contMDiffOn_chart (I:=PC) (x:=i)) (contMDiffOn_chart_symm (I:=PC) (x:=i))
     forward back q β cb yt G rot (isom q x) (rotates q x)
  have columns:=the_inverse_clock_of_the_genuine_charged_extreme_switch_uses_the_actual_spatial_derivative_of_its_old_angle_and_the_literal_opposite_stationary_speed_on_the_time_column
     L σ side gap ε sg P flow θ forward i z cb yt
  have dy:J w=w':=cur.2.2
  have gv(u v:Ω):F.γ j (s,η) (J u) (J v)=g u v:=(scr _ _).trans ((cur.2.1 u v).trans (gram u v).symm)
  have pull:=the_parameter_dependent_metric_of_the_actual_installed_extreme_cap_pulls_back_exactly_to_its_full_static_cylinder_with_its_same_rotating_drift_on_both_pages
      F j s Z kind sS live gap ε a.2.1 σ side ep up gp sg ss gunit tunit radius g Y w' w J gv dy Yt Wt
      (fun v:V=>fderiv ℝ h z (R₀.symm v)) columns (R₀ (eAxis k)) (R₀ (eAxis b))
  rw [R₀.symm_apply_apply,R₀.symm_apply_apply] at pull
  have nz:side≠0:=by intro hn;rw [hn] at ss;norm_num at ss
  have hs:=the_true_inverse_material_chart_of_the_extreme_signed_switch_has_a_smooth_physical_inverse_and_exactly_the_required_nonsingular_temporal_coframe
     L σ side gap ε sg nz gp.ne' ep.ne' P flow θ forward back i z
  have y':P.eval (-(σ*(σ*a.1/ε))) x=y:=by
     change P.eval _ x=P.eval (-a.1/ε) x
     rw [show -(σ*(σ*a.1/ε))= -a.1/ε by field_simp;linear_combination -a.1*sg]
  have dh:DifferentiableAt ℝ h z:=(hs cb (y'.symm ▸ yt)).1.differentiableAt (by simp)
  rw [actualPulledCapSlot h cap z dh]
  change actualFillingPair4 (F.producesIntrinsicCaps.writtenModel j s Z) _ _=_
  rw [pull,normal]
  let u:=originalLinearPhaseReading (eAxis b)
  let v:=originalLinearPhaseReading (eAxis k)
  change c30rTod5StationaryPhysicalCappedTube (Γ x*a.2.1^2) (Γ x/a.2.1^2) g (a.2.1 • w) v u=
      actualNHDegenerateStaticTimeModel g (Γ x) a.2.1 w u v
  simp only [c30rTod5StationaryPhysicalCappedTube,actualNHDegenerateStaticTimeModel,smul_smul]
  rw [sym,show v.1*a.2.1=a.2.1*v.1 by ring,show u.1*a.2.1=a.2.1*u.1 by ring]
  ring

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_physical_cap_side_of_the_actual_installed_double_in_its_true_signed_inverse_coordinates_is_exactly_the_stationary_limit_of_the_original_degenerate_end
