import integration_tod3.RestActualInnerCutoffBudgetIntegrability
import integration_tod3.RestActualAtlasMassRigidity

/-! The actual endwise cutoff costs are read in the real
geometric radial covector of the same maximal metric. In a
compact face use rho=exp(-sigma); N=O(rho) cancels exactly
the potentially singular logarithmic derivative. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford Recovery Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem rest_mass_actual_cutoff_quadratic_rescales
    (A : Matrix Ix3 Ix3 ℝ) (a : Ix3→ℝ) (c : ℝ) :
    spinPhysicalQuadratic A (fun j=>c*a j)=c^2*spinPhysicalQuadratic A a := by
  unfold spinPhysicalQuadratic
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>by ring))

theorem RestMassActualEscapingCollar.paste_actual_native_cotangent
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (ψ : ℝ→ℝ) (a : ℝ) (x : Y) (hx : x∈P.U)
    (d : DifferentiableAt ℝ ψ (P.σ x)) :
    ∀ i,restMassActualAtlasCotangent A (P.paste ψ a) x i=
      deriv ψ (P.σ x)*restMassActualAtlasCotangent A P.σ x i := by
  let e := A.chart x
  let z := e x
  have xs := A.memSource x
  have Z := e.map_source xs
  have E : e.symm z=x := e.left_inv xs
  have R : ContinuousAt e.symm z :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds Z)
  have D : DifferentiableAt ℝ (P.σ ∘ e.symm) z :=
    (P.localSmooth x z Z (E.symm ▸ hx)).differentiableAt (by simp)
  have hψ : HasDerivAt ψ (deriv ψ (P.σ x)) ((P.σ ∘ e.symm) z) := by
    change HasDerivAt ψ (deriv ψ (P.σ x)) (P.σ (e.symm z))
    rw [E]
    exact d.hasDerivAt
  have eq : (P.paste ψ a ∘ e.symm)=ᶠ[𝓝 z](ψ ∘ P.σ ∘ e.symm) := by
    have q : ∀ᶠ y in 𝓝 z,e.symm y∈P.U := R.eventually (P.openU.mem_nhds (E.symm ▸ hx))
    exact q.mono (fun _ h=>ite_eq_left h)
  have F' := (hψ.comp_hasFDerivAt z D.hasFDerivAt).congr_of_eventuallyEq eq
  intro i
  unfold restMassActualAtlasCotangent normCutSpatialPartial
  change fderiv ℝ (P.paste ψ a ∘ e.symm) z (endUnitAxis i)=_
  rw [F'.fderiv,_root_.smul_apply,smul_eq_mul]

theorem RestMassActualEscapingCollar.paste_actual_native_normSq
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (ψ : ℝ→ℝ) (a : ℝ) (x : Y) (hx : x∈P.U)
    (d : DifferentiableAt ℝ ψ (P.σ x)) :
    restMassActualAtlasCotangentNormSq A (P.paste ψ a) x=
      (deriv ψ (P.σ x))^2*restMassActualAtlasCotangentNormSq A P.σ x := by
  unfold restMassActualAtlasCotangentNormSq
  rw [funext (P.paste_actual_native_cotangent ψ a x hx d)]
  exact rest_mass_actual_cutoff_quadratic_rescales _ _ _

theorem rest_mass_actual_cutoff_native_normSq_nonnegative
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (hA : RestMassAtlasMetricPositive A) (u : Y→ℝ) (x : Y) :
    0≤restMassActualAtlasCotangentNormSq A u x := by
  let z := A.chart x x
  let G := A.metric x z
  let v := restMassActualAtlasCotangent A u x
  have Hz := (A.chart x).map_source (A.memSource x)
  have G0 : IsUnit G.det := isUnit_iff_ne_zero.mpr (A.metricPositive x z Hz).ne'
  by_cases p : v=0
  · change 0≤spinPhysicalQuadratic G⁻¹ v
    rw [p]
    simp [spinPhysicalQuadratic]
  · exact (rest_mass_actual_inverse_positive_of_same_spatial_metric G G0 (hA x z Hz) v p).le

theorem RestMassActualEscapingCollar.real_face_rho_native_cotangent_payment
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (ρ N : Y→ℝ)
    (read : ∀ x∈P.U,ρ x=Real.exp (-P.σ x))
    (φ : ℝ→ℝ) (base : ℝ) (x : Y) (hx : x∈P.U)
    (d : DifferentiableAt ℝ φ (P.σ x)) :
    (N x)^2*restMassActualAtlasCotangentNormSq A (P.paste φ base) x=
      (N x/ρ x)^2*(deriv φ (P.σ x))^2*restMassActualAtlasCotangentNormSq A ρ x := by
  let g := fun y : ℝ=>Real.exp (-y)
  have gd : HasDerivAt g (-(g (P.σ x))) (P.σ x) := by
    have J := (Real.hasDerivAt_exp (-(P.σ x))).comp (P.σ x) ((hasDerivAt_id (𝕜:=ℝ) (P.σ x)).neg)
    simpa only [g,Function.comp_def,mul_neg,mul_one] using J
  have H : restMassActualAtlasCotangentNormSq A (P.paste g 0) x=
      (ρ x)^2*restMassActualAtlasCotangentNormSq A P.σ x := by
    rw [P.paste_actual_native_normSq g 0 x hx gd.differentiableAt,gd.deriv,neg_sq,read x hx]
  have J : restMassActualAtlasCotangent A ρ x=restMassActualAtlasCotangent A (P.paste g 0) x := by
    funext i
    let e := A.chart x
    let z := e x
    have zT := e.map_source (A.memSource x)
    have E : e.symm z=x := e.left_inv (A.memSource x)
    have D := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds zT)).tendsto
    rw [E] at D
    have eq : ρ ∘ e.symm=ᶠ[𝓝 z](P.paste g 0 ∘ e.symm) := by
      filter_upwards [D.eventually (P.openU.mem_nhds hx)] with y hy
      change ρ (e.symm y)=P.paste g 0 (e.symm y)
      have V : P.paste g 0 (e.symm y)=g (P.σ (e.symm y)) := ite_eq_left hy
      rw [V,read _ hy]
    unfold restMassActualAtlasCotangent normCutSpatialPartial
    rw [eq.fderiv_eq]
  rw [P.paste_actual_native_normSq φ base x hx d]
  have E : restMassActualAtlasCotangentNormSq A ρ x=restMassActualAtlasCotangentNormSq A (P.paste g 0) x := by
    unfold restMassActualAtlasCotangentNormSq
    rw [J]
  rw [E,H]
  have ρ0 : ρ x≠0 := (read x hx).trans_ne (Real.exp_ne_zero _)
  field_simp [ρ0]

#print axioms rest_mass_actual_cutoff_quadratic_rescales
#print axioms RestMassActualEscapingCollar.paste_actual_native_normSq
#print axioms rest_mass_actual_cutoff_native_normSq_nonnegative
#print axioms RestMassActualEscapingCollar.real_face_rho_native_cotangent_payment
end
end EMClassification.Tod3.RestHarmonic
