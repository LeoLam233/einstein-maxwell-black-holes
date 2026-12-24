import TOD4_GRAPH_ACTUAL_OUTER_HEIGHT_SAME_TRUNCATED_HAAR_ASSEMBLY_R7
import TOD4_GRAPH_ACTUAL_OUTER_ZERO_FILLED_TRUNCATION_LIPSCHITZ_R3
import TOD4_GRAPH_ACTUAL_OUTER_ZERO_FILLED_TRUNCATION_EXACT_ENERGY_R3
import TOD4_GRAPH_ACTUAL_OUTER_BALL_EXACT_RADIUS_CANCELLATION_R2
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The actual maximal-graph outer barrier closes on the same
annulus, once its true signed test has supplied the energy.
The open synthetic inner ball is only an analytic zero fill.
The coefficient is exactly independent of the truncated outer radius. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section

theorem actualOuterHeight_uniform_from_same_physical_annulus_clipped_energy
    (R R₀ B E : ℝ) (R0 : 0<R) (R00 : 0<R₀) (B0 : 0<B) (E0 : 0≤E)
    (u : SpaceModel→ℝ) (L : NNReal)
    (C : ∀ x,R₀≤‖x‖→ContinuousAt u x) (S : ∀ x,‖x‖=R₀→|u x|≤B)
    (D : ∀ x∈ball (0:SpaceModel) (2*R),R₀<‖x‖→
      DifferentiableAt ℝ u x ∧ ‖fderiv ℝ u x‖≤(L:ℝ))
    (I : IntegrableOn (fun x=>‖fderiv ℝ (actualOuterSignedHeightTruncation B u) x‖^2)
        ({x : SpaceModel | R₀<‖x‖}∩ball (0:SpaceModel) (2*R)) volume)
    (J : (∫ x in {x : SpaceModel | R₀<‖x‖}∩ball (0:SpaceModel) (2*R),
        ‖fderiv ℝ (actualOuterSignedHeightTruncation B u) x‖^2)≤E^2) :
    ∀ x∈ball (0:SpaceModel) (2*R), R₀<‖x‖→|u x|≤
      B+2*(8/(3*((volume : Measure SpaceModel).real (ball (0:SpaceModel) 1))))*
        ((L:ℝ)*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*E) := by
  let U := ball (0:SpaceModel) (2*R)
  let A := {x : SpaceModel | R₀<‖x‖}
  let U' := closedBall (0:SpaceModel) (2*R)
  let z := actualOuterHeightZeroFilled B R₀ u
  let b := fun x : SpaceModel=>if ‖x‖≤R₀ then 0 else u x
  let μ := (volume : Measure SpaceModel)
  let W := fun x=>‖fderiv ℝ (actualOuterSignedHeightTruncation B u) x‖^2
  have Uo : IsOpen U := isOpen_ball
  have Aopen : IsOpen A := isOpen_lt continuous_const continuous_norm
  have Am := Aopen.measurableSet
  have Ufinite : μ U<⊤ := lt_of_le_of_lt (measure_mono ball_subset_closedBall)
    (isCompact_closedBall (0:SpaceModel) (2*R)).measure_lt_top
  have Kfinite : μ (ball (0:SpaceModel) 1)<⊤ := lt_of_le_of_lt (measure_mono ball_subset_closedBall)
    (isCompact_closedBall (0:SpaceModel) 1).measure_lt_top
  have r : 0<2*R := by positivity
  have P : 0<μ.real U :=
    ENNReal.toReal_pos (measure_ball_pos μ (0:SpaceModel) r).ne' Ufinite.ne
  have unitP : 0<μ.real (ball (0:SpaceModel) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ (0:SpaceModel) zero_lt_one).ne' Kfinite.ne
  have LP := actualOuterHeight_same_filled_truncation_LipschitzOn_convex_ball
    R₀ B B0 u U (convex_ball _ _) L C S D
  obtain ⟨w,Lw,hRead⟩ := LP.extend_real
  have Wz : EqOn w z U := hRead.symm
  have wI : IntegrableOn w U μ :=
    (Lw.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0:SpaceModel) (2*R))).mono_set ball_subset_closedBall
  have Eqw (x : SpaceModel) (X : x∈U) : w x=actualOuterSignedHeightTruncation B b x :=
    (Wz X).trans (congrFun (actualOuterHeight_same_zero_filled_truncation_reads_true_outer_height B R₀ B0.le u) x)
  have Wd : (fun x=>‖fderiv ℝ w x‖^2)=ᵐ[μ.restrict U] A.indicator W := by
    filter_upwards [ae_restrict_mem Uo.measurableSet,
      ae_restrict_of_ae (actualOuterHeight_same_filled_truncation_ae_gradient_exact B R₀ R00 u)] with x X Q
    have Fx : (w : SpaceModel→ℝ)=ᶠ[𝓝 x] z :=
      (Uo.eventually_mem X).mono (fun _ Y=>Wz Y)
    change ‖fderiv ℝ w x‖^2=A.indicator W x
    rw [Fx.fderiv_eq]
    exact Q
  have IW' : Integrable (A.indicator W) (μ.restrict U) := by
    apply (integrable_indicator_iff Am).mpr
    change Integrable W ((μ.restrict U).restrict A)
    rw [Measure.restrict_restrict Am]
    exact I
  have Iw : IntegrableOn (fun x=>‖fderiv ℝ w x‖^2) U μ := IW'.congr Wd.symm
  have en : (∫ x in U,‖fderiv ℝ w x‖^2)≤E^2 := by
    rw [integral_congr_ae Wd,integral_indicator Am,Measure.restrict_restrict Am]
    exact J
  have Z : (0:SpaceModel)∈U := mem_ball_self r
  have Z0 : w 0=0 := (Wz Z).trans (by
    change (if ‖(0:SpaceModel)‖≤R₀ then (0:ℝ) else _) = 0
    rw [norm_zero,ite_eq_left R00.le])
  have Q := actualOuterHeight_same_truncated_Haar_mean_with_its_actual_energy
    U (convex_ball _ _) Uo.measurableSet Ufinite P b w Lw
    B (4*R) E B0.le (by positivity) E0 Eqw 0 Z Z0
    (fun x X y Y=>actualOuterHeight_true_ball_two_rays_have_diameter_four_R R x y X Y) wI Iw en
  have EqR := actualOuterHeight_native_ball_volume_ratio_is_radius_independent R R0 unitP
  change ((4*R)^3/3)/(μ.real U)=_ at EqR
  rw [EqR] at Q
  intro x X Xr
  have Qx := Q x X
  change |if ‖x‖≤R₀ then (0:ℝ) else u x|≤_ at Qx
  rwa [ite_eq_right Xr.not_ge] at Qx

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuterHeight_uniform_from_same_physical_annulus_clipped_energy