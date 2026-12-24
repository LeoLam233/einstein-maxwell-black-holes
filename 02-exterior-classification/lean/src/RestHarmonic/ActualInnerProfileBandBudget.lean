import integration_tod3.RestActualInnerNativeCutoffChain
import integration_tod3.RestActualInnerLapseCutoffPrice

/-! Actual collar profile budgets without auxiliary weighted
integrability assumptions. Both the transition and companion are
controlled by the same true compact band and its geometric
weight N²|d sigma|². -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [LocallyCompactSpace Y]
  {A : ActualSpatialMetricAtlas Y}

theorem RestMassActualEscapingCollar.actual_profile_band_budget
    (P : RestMassActualEscapingCollar A) (N : Y→ℝ) (Nc : Continuous N)
    (hA : RestMassAtlasMetricPositive A) (ψ : ℝ→ℝ) (l r v C d : ℝ)
    (vl : P.base-1≤l) (lr : l≤r)
    (hψ : ContDiff ℝ ∞ ψ) (nn : ∀ x,0≤ψ x) (v0 : 0≤v) (_C0 : 0≤C)
    (below : ∀ x<l,ψ x=v) (above : ∃ w,∀ x>r,ψ x=w)
    (derivBound : ∀ x∈Icc l r,|deriv ψ x|≤C)
    (price : ∀ x∈{x | x∈P.U ∧ P.σ x∈Icc l r},
      (N x)^2*restMassActualAtlasCotangentNormSq A P.σ x≤d) :
    let B := {x | x∈P.U ∧ P.σ x∈Icc l r}
    let Z := fun x=>(N x)^2*restMassActualAtlasCotangentNormSq A (P.paste ψ v) x
    Integrable Z A.volume ∧ 0≤(∫ x,Z x ∂A.volume) ∧
      (∫ x,Z x ∂A.volume)≤C^2*((A.volume B).toReal*d) := by
  intro B Z
  let χ := P.paste ψ v
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have Bc : IsCompact B := P.compactBand l r vl lr
  have Bm : MeasurableSet B := Bc.isClosed.measurableSet
  have Bf : A.volume B≠⊤ := Bc.measure_lt_top.ne
  have xs : restActualSpatialWrittenSmooth A χ := P.paste_written_smooth ψ l v vl hψ below
  have x0 (x : Y) : 0≤χ x := by
    classical
    by_cases hx : x∈P.U
    · rw [show χ x=ψ (P.σ x) from ite_eq_left hx]
      exact nn _
    · rw [show χ x=v from ite_eq_right hx]
      exact v0
  have off (x : Y) (hx : x∉B) : ∃ u : ℝ,χ=ᶠ[𝓝 x](fun _=>u) := by
    by_cases h : x∈{q | q∈P.U ∧ l≤P.σ q}
    · have k : r<P.σ x := lt_of_not_ge (fun q=>hx ⟨h.1,h.2,q⟩)
      obtain ⟨w,W⟩ := above
      refine ⟨w,?_⟩
      classical
      filter_upwards [P.openU.eventually_mem h.1,
        (P.written_coordinate_continuous_at_actual_point x h.1).eventually (Ioi_mem_nhds k)] with y hy yr
      rw [show χ y=ψ (P.σ y) from ite_eq_left hy]
      exact W _ yr
    · exact ⟨v,P.paste_is_locally_constant_below_band ψ l v vl below x h⟩
  have ZI := rest_mass_actual_weighted_cutoff_normSq_integrable_of_compact_band A N χ
    Nc xs x0 B Bc off
  have Z0 (x : Y) : 0≤Z x :=
    mul_nonneg (sq_nonneg _) (rest_mass_actual_cutoff_native_normSq_nonnegative hA χ x)
  have offZ (x : Y) (hx : x∉B) : Z x=0 := by
    obtain ⟨u,eu⟩ := off x hx
    let e := A.chart x
    have xS := A.memSource x
    have Ez := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source xS))
    have Je : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have E := Ez.tendsto
      rwa [e.left_inv xS] at E
    have R : χ ∘ e.symm=ᶠ[𝓝 (e x)](fun _=>u) := eu.comp_tendsto Je
    have J : restMassActualAtlasCotangent A χ x=0 := by
      funext i
      unfold restMassActualAtlasCotangent normCutSpatialPartial
      have E : fderiv ℝ (fun _ : SpaceModel=>u) (e x)=0 := (hasFDerivAt_const u (e x)).fderiv
      rw [R.fderiv_eq,E,_root_.zero_apply,Pi.zero_apply]
    unfold Z restMassActualAtlasCotangentNormSq
    rw [J]
    simp [spinPhysicalQuadratic]
  have cap (x : Y) (hx : x∈B) : Z x≤C^2*d := by
    have hD := P.paste_actual_native_normSq ψ v x hx.1 (hψ.differentiable (by simp) (P.σ x))
    let e := (deriv ψ (P.σ x))
    have H : e^2≤C^2 := by
      rw [←sq_abs e]
      exact pow_le_pow_left₀ (abs_nonneg _) (derivBound _ hx.2) 2
    have R : 0≤(N x)^2*restMassActualAtlasCotangentNormSq A P.σ x :=
      mul_nonneg (sq_nonneg _) (rest_mass_actual_cutoff_native_normSq_nonnegative hA P.σ x)
    unfold Z
    rw [hD]
    calc
      _=e^2*((N x)^2*restMassActualAtlasCotangentNormSq A P.σ x) := by ring
      _≤C^2*((N x)^2*restMassActualAtlasCotangentNormSq A P.σ x) := mul_le_mul_of_nonneg_right H R
      _≤_ := mul_le_mul_of_nonneg_left (price x hx) (sq_nonneg _)
  have Lift (x : Y) : Z x≤B.indicator (fun _=>C^2*d) x := by
    by_cases hx : x∈B
    · rw [Set.indicator_of_mem hx]
      exact cap x hx
    · rw [Set.indicator_of_notMem hx,offZ x hx]
  have I : Integrable (B.indicator (fun _ : Y=>C^2*d)) A.volume :=
    (integrable_indicator_iff Bm).mpr (integrableOn_const Bf)
  have H := integral_mono ZI I Lift
  rw [integral_indicator Bm,integral_const] at H
  refine ⟨ZI,integral_nonneg Z0,H.trans_eq ?_⟩
  simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  ring

#print axioms RestMassActualEscapingCollar.actual_profile_band_budget
end
end EMClassification.Tod3.RestHarmonic
