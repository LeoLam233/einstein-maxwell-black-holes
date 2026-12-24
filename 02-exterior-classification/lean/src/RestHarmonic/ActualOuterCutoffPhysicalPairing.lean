import integration_tod3.RestActualOuterCutoffWithInnerEnds
import integration_tod3.RestActualOneEndLapseEnergy

/-! The original outer cutoff need not itself have compact support
on a section with inner ends. Its genuine differential is still
supported on the same compact physical outer shell and its signed
pairing is the actual angular flux average. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford SwitchedFlux Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem rest_actual_outer_pairing_integrable_on_its_true_compact_shell
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [LocallyCompactSpace Y]
    {A : ActualSpatialMetricAtlas Y} (W : RestActualSpatialDivergenceField A)
    (p : Y) (φ : Y→ℝ) (φs : restActualSpatialWrittenSmooth A φ)
    (a b : ℝ) (a0 : 0<a) (ab : a<b) (shell : restActualExteriorAnnulus a b⊆(A.chart p).target)
    (germ : ∀ y∈(A.chart p).target,
      (φ ∘ (A.chart p).symm)=ᶠ[𝓝 y](fun z=>1-restActualExteriorRadialTest a b z))
    (off : ∀ x∉(A.chart p).source,W.pairing φ x=0) :
    Integrable (W.pairing φ) A.volume := by
  let e := A.chart p
  let χ := restActualExteriorRadialTest a b
  let K := e.symm '' restActualExteriorAnnulus a b
  have Ka : IsCompact (restActualExteriorAnnulus a b) := by
    have E : restActualExteriorAnnulus a b=Metric.closedBall (0:SpaceModel) b ∩ (Metric.ball 0 a)ᶜ := by
      ext y
      change (a≤‖y‖ ∧ ‖y‖≤b) ↔ (dist y 0≤b ∧ ¬dist y 0<a)
      rw [dist_zero_right,not_lt]
      exact and_comm
    rw [E]
    exact (isCompact_closedBall _ _).inter_right Metric.isOpen_ball.isClosed_compl
  have Kc : IsCompact K := Ka.image_of_continuousOn (e.symm.continuousOn.mono shell)
  have pZ (x : Y) (X : x∉K) : W.pairing φ x=0 := by
    by_cases xs : x∈e.source
    · let y := e x
      have Y : y∈e.target := e.map_source xs
      have Ya : y∉restActualExteriorAnnulus a b :=
        fun H=>X ⟨y,H,e.left_inv xs⟩
      have T := W.pairing_read_in_any_chart φ φs p x xs
      rw [(germ y Y).fderiv_eq] at T
      have Cχ : DifferentiableAt ℝ χ y :=
        (actual_MP_distance_rise_smooth 0 a b a0 ab).differentiable (by simp) y
      have D := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) y).sub Cχ.hasFDerivAt
      change HasFDerivAt (fun z=>1-χ z) _ y at D
      have I : fderiv ℝ χ y=0 := actual_MP_distance_rise_fderiv_off_closed_shell 0 y a b a0 ab
        (by change ‖y‖∉Icc a b at Ya; rwa [sub_zero])
      rw [D.fderiv,I,sub_zero,_root_.zero_apply] at T
      exact T
    · exact off x xs
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  apply (W.pairing_continuous φ φs).integrable_of_hasCompactSupport
  apply Kc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Kc.isClosed
  intro x hx
  by_contra H
  exact hx (pZ x H)

#print axioms rest_actual_outer_pairing_integrable_on_its_true_compact_shell
end
end EMClassification.Tod3.RestHarmonic
