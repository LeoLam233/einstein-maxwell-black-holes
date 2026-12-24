import integration_tod3.RestActualSpatialDivergencePairing

/-! Multiplying one actual vector by a spatial test function makes
exactly φ div X+dφ(X), both in every written chart and in the common
physical volume. This is not an independent scalar replacement. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford ContinuousLinearMap
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem rest_actual_native_written_smooth_is_continuous
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (φ : M→ℝ) (φs : restActualSpatialWrittenSmooth A φ) :
    Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := A.chart x
  have h := A.memSource x
  have T : ContinuousAt (φ ∘ e.symm) (e x) :=
    ((φs x).continuousOn (e x) (e.map_source h)).continuousAt (e.open_target.mem_nhds (e.map_source h))
  have B := T.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds h))
  apply B.congr
  filter_upwards [e.open_source.mem_nhds h] with y hy
  change φ (e.symm (e y))=φ y
  rw [e.left_inv hy]

def RestActualSpatialDivergenceField.cutoff
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (φ : M→ℝ)
    (φs : restActualSpatialWrittenSmooth A φ) :
    RestActualSpatialDivergenceField A := by
  refine {
    vector := fun p y=>φ ((A.chart p).symm y) • W.vector p y
    smooth := fun p=>(φs p).smul (W.smooth p)
    divergence := fun x=>φ x*W.divergence x+W.pairing φ x
    divContinuous :=
      ((rest_actual_native_written_smooth_is_continuous φ φs).mul W.divContinuous).add
        (W.pairing_continuous φ φs)
    changes := ?_
    actual_div := ?_ }
  · intro p q x hx
    have P := (A.chart p).left_inv hx.1
    have Q := (A.chart q).left_inv hx.2
    rw [P,Q,map_smul,W.changes p q x hx]
  · intro p y hy
    let e := A.chart p
    let x := e.symm y
    let ρ := actualHorizontalChartDensity (A.metric p)
    have px : x∈e.source := e.map_target hy
    have xy : e x=y := e.right_inv hy
    have S : ContDiffOn ℝ ∞ ρ e.target :=
      (actualMatrix_det_contDiffOn _ _ (A.metricSmooth p)).sqrt
        (fun z hz=>(A.metricPositive p z hz).ne')
    have R (i : Ix3) : DifferentiableAt ℝ (fun z=>ρ z*W.vector p z i) y := by
      let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
      have C : ContDiffOn ℝ ∞ (fun z=>W.vector p z i) e.target := by
        change ContDiffOn ℝ ∞ (L ∘ W.vector p) e.target
        exact L.contDiff.comp_contDiffOn (W.smooth p)
      exact ((((S.mul C) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
    have Cd := (((φs p) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have H := rest_mass_true_cutoff_density_product_divergence ρ
      (fun z=>W.divergence (e.symm z)) (W.vector p) (φ ∘ e.symm) y Cd R (W.actual_div p y hy)
    have P := W.pairing_read_in_any_chart φ φs p x px
    change W.pairing φ x=fderiv ℝ (φ ∘ e.symm) (e x) (W.vector p (e x)) at P
    rw [xy] at P
    rw [P]
    have E (i : Ix3) : (fun z=>ρ z*(φ (e.symm z) • W.vector p z) i)=
        (fun z=>φ (e.symm z)*(ρ z*W.vector p z i)) := by
      funext z
      change ρ z*(φ (e.symm z)*W.vector p z i)=_
      ring
    change (∑ i : Ix3,normCutSpatialPartial (fun z=>ρ z*(φ (e.symm z) • W.vector p z) i) y i)=_
    simp_rw [E]
    exact H

theorem RestActualSpatialDivergenceField.cutoff_zero_off_tsupport
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (φ : M→ℝ)
    (φs : restActualSpatialWrittenSmooth A φ) (x : M) (hx : x∉tsupport φ) :
    (W.cutoff φ φs).divergence x=0 := by
  let e := A.chart x
  let z := e x
  have xs := A.memSource x
  have zT := e.map_source xs
  have L : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have D := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds zT)).tendsto
    rw [e.left_inv xs] at D
    exact D
  have B : (φ ∘ e.symm)=ᶠ[𝓝 z](fun _=>(0:ℝ)) :=
    (L.eventually ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx)).mono
      (fun y ht=>by
        change φ (e.symm y)=0
        exact image_eq_zero_of_notMem_tsupport ht)
  have P : W.pairing φ x=0 := by
    unfold RestActualSpatialDivergenceField.pairing
    rw [B.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) z).fderiv]
    rfl
  change φ x*W.divergence x+W.pairing φ x=0
  rw [image_eq_zero_of_notMem_tsupport hx,P,zero_mul,add_zero]

#print axioms rest_actual_native_written_smooth_is_continuous
#print axioms RestActualSpatialDivergenceField.cutoff
#print axioms RestActualSpatialDivergenceField.cutoff_zero_off_tsupport
end
end EMClassification.Tod3.RestHarmonic
