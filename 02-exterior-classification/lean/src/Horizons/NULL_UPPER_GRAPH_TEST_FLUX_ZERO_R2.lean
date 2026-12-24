import TOD6_HORIZON_UPPER_SUPPORT_CHART_FLUX_ZERO_R4
import TOD6_HORIZON_SIGNED_CONORMAL_FLUX_R2
import NULL_AREA_AFFINE_RAY_TEST_JET

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- No free conormal slot: the exact actual graph projection, pulled
back metric, chart gradient and continuum test are used on both
sides of the integrated identity. -/
theorem horizon_null_upper_graph_test_flux_zero
    (G : Cov2) (P : SpaceModel → SpaceTimeModel)
    (e : OpenPartialHomeomorph SpaceModel SpaceModel)
    (he : (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ P)
    (φ : SpaceTimeModel → ℝ) (hφ : Differentiable ℝ φ)
    {a b : ℝ} (hab : a ≤ b) (B : Set LabelPlane) (hB : MeasurableSet B)
    (w : LabelPlane → ℝ) :
    let F := nullAreaGraphProjection ∘ P
    let D := rayParameterFrame.symm ⁻¹' (Ioc a b ×ˢ B)
    let q := fun c => P c 0
    let height := q ∘ e.symm
    let J := fluxBoxFrame 1 (by norm_num)
    let ρ := fun x => chartVolumeDensity G (J (height x,x))
    let V := fun x => J.symm (chartGradient G φ (J (height x,x)))
    let k := fun c => fderiv ℝ P c ((EuclideanSpace.basisFun (Fin 3) ℝ) 0)
    let ψ := fun t y => φ (P (rayParameterFrame (t,y)))
    let Dψ := fun t y => chartB G (P (rayParameterFrame (t,y))) (k (rayParameterFrame (t,y)))
      (chartGradient G φ (P (rayParameterFrame (t,y))))
    (∀ x ∈ D, x ∈ e.source) →
    (∀ x ∈ D, ContDiffAt ℝ (1+1) P x) →
    (∀ x ∈ D, (fderiv ℝ F x).det ≠ 0) →
    (∀ x ∈ D, ∀ u v, chartB G (P x) u v = chartB G (P x) v u) →
    (∀ y ∈ B, ∀ t ∈ uIcc a b, DifferentiableAt ℝ P (rayParameterFrame (t,y)) ∧
      IsUnit (G (P (rayParameterFrame (t,y)))).det) →
    (∀ x ∈ D, (G (P x)).det < 0) →
    (∀ x ∈ D, ∀ i : Fin 3, chartB G (P x) (k x)
      (fderiv ℝ P x ((EuclideanSpace.basisFun (Fin 3) ℝ) i)) = 0) →
    (∀ x ∈ D, chartB G (P x) (eAxis 0) (k x) ≠ 0) →
    (∀ x ∈ D,
      let Bx := chartB G (P x)
      let U := fun i => fderiv ℝ P x ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
      let Δ := rayGramDet (Bx (U 1) (U 1)) (Bx (U 1) (U 2)) (Bx (U 2) (U 2))
      let κ := Bx (eAxis 0) (U 0)
      0 ≤ Δ ∧ (|κ| / κ) * Real.sqrt Δ = w (rayParameterFrame.symm x).2) →
    (∀ y ∈ B, IntervalIntegrable (fun t => Dψ t y) volume a b) →
    (∀ y ∈ B, ψ a y = 0 ∧ ψ b y = 0) →
    Integrable (fun p : ℝ × LabelPlane => w p.2 * Dψ p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod ((volume : Measure LabelPlane).restrict B)) →
    (∫ x in F '' D, nullAreaGraphFluxDensity height ρ V x) = 0 := by
  dsimp only
  intro hSrc hP hDet hSym hDer hG hNull hκ hWeight hInt hEnd hI
  let F := nullAreaGraphProjection ∘ P
  let D := rayParameterFrame.symm ⁻¹' (Ioc a b ×ˢ B)
  let height := (fun c => P c 0) ∘ e.symm
  let J := fluxBoxFrame 1 (by norm_num)
  let ρ := fun x => chartVolumeDensity G (J (height x,x))
  let V := fun x => J.symm (chartGradient G φ (J (height x,x)))
  let k := fun c => fderiv ℝ P c ((EuclideanSpace.basisFun (Fin 3) ℝ) 0)
  let ψ := fun t y => φ (P (rayParameterFrame (t,y)))
  let Dψ := fun t y => chartB G (P (rayParameterFrame (t,y))) (k (rayParameterFrame (t,y)))
    (chartGradient G φ (P (rayParameterFrame (t,y))))
  let ψB := fun t y => B.indicator (ψ t) y
  let DψB := fun t y => B.indicator (Dψ t) y
  have hDb (y t) (ht : t ∈ uIcc a b) : HasDerivAt (fun s => ψB s y) (DψB t y) t := by
    by_cases hy : y ∈ B
    · obtain ⟨h1,h2⟩ := hDer y hy t ht
      simpa only [ψB,DψB,indicator_of_mem hy] using nullArea_affine_rayTest_derivative G P φ t y h1 (hφ _) h2
    · simpa only [ψB,DψB,indicator_of_notMem hy] using (hasDerivAt_const t (0:ℝ))
  have hIb (y) : IntervalIntegrable (fun t => DψB t y) volume a b := by
    by_cases hy : y ∈ B
    · simpa only [DψB,indicator_of_mem hy] using hInt y hy
    · simpa only [DψB,indicator_of_notMem hy] using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume a b)
  have hEb (y) : ψB a y = 0 ∧ ψB b y = 0 := by
    by_cases hy : y ∈ B
    · simpa only [ψB,indicator_of_mem hy] using hEnd y hy
    · simp only [ψB,indicator_of_notMem hy,and_self]
  have hE : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioc a b)).prod ((volume : Measure LabelPlane).restrict B)),
      w p.2 * DψB p.1 p.2 = w p.2 * Dψ p.1 p.2 := by
    rw [Measure.prod_restrict,ae_restrict_iff' (measurableSet_Ioc.prod hB)]
    exact Eventually.of_forall (fun _ hp => by simp only [DψB,indicator_of_mem hp.2])
  apply horizon_upper_support_chart_flux_zero F (fderiv ℝ F)
    (nullAreaGraphFluxDensity height ρ V) B hB w ψB DψB hab hDb hIb hEb (hI.congr (Filter.EventuallyEq.symm hE))
  · intro x hx
    have h : HasFDerivAt F (nullAreaGraphProjection.comp (fderiv ℝ P x)) x :=
      nullAreaGraphProjection.hasFDerivAt.comp x ((hP x hx).differentiableAt (by decide)).hasFDerivAt
    rw [h.fderiv]
    exact h.hasFDerivWithinAt
  · rw [show F = (e : SpaceModel → SpaceModel) from he.symm]
    exact e.injOn.mono hSrc
  · intro x hx
    have hfx : height (F x) = P x 0 := by
      change P (e.symm (F x)) 0 = _
      rw [show F x = e x from (congrFun he x).symm,e.left_inv (hSrc x hx)]
    have h := horizon_upper_support_conormal_screen_flux_signed G P e (hP x hx) he (hSrc x hx)
      (hDet x hx) (hSym x hx) (hG x hx) (chartGradient G φ) height hfx
      (hNull x hx) (hκ x hx) (hWeight x hx).1
    have hUpdate : rayParameterFrame ((rayParameterFrame.symm x).1,(rayParameterFrame.symm x).2) = x :=
      rayParameterFrame.apply_symm_apply x
    have hLabel : (rayParameterFrame.symm x).2 ∈ B := hx.2
    rw [h,(hWeight x hx).2]
    simp only [DψB,indicator_of_mem hLabel,Dψ,hUpdate,k]

end
end EMClassification
#print axioms EMClassification.horizon_null_upper_graph_test_flux_zero
