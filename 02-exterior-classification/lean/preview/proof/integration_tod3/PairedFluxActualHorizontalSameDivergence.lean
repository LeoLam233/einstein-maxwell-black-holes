import TOD4_HORIZONTAL_ACTUAL_CURVATURE_CLOSED_R2
import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4
import integration_tod3.PairedFluxActualNativeBookDensity
import integration_tod3.SpinActualNativeEnergyGerms

/-! Same physical §6 → §8 divergence bridge. The metric
density of the genuine horizontal lift is divided out using
its positivity. In particular the source-free magnetic and
curvature divergences are not separate assumptions in the
paired scalar test. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem actual_horizontal_weak_density_is_true_intrinsic_divergence
    (h : SpatialCov2) (V : SpaceModel→Tangent) (y : SpaceModel)
    (det : 0<(h y).det) (hD : ∀ a b,DifferentiableAt ℝ (fun z=>h z a b) y)
    (hS : ∀ᶠ z in 𝓝 y,(h z).transpose=h z)
    (vD : ∀ i,DifferentiableAt ℝ (fun z=>V z i) y) :
    horizontalDensitizedDivergence (actualHorizontalChartDensity h) V y=
      actualHorizontalIntrinsicDivergence h V y := by
  unfold horizontalDensitizedDivergence
  rw [actualHorizontal_density_divergence_true h V y det hD hS vD]
  exact (mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr det).ne')

theorem actual_horizontal_curvature_true_intrinsic_divergence_zero
    (h : SpatialCov2) (α : SpatialOneSlots) (y : SpaceModel)
    (c : SpaceModel→Tangent)
    (det : 0<(h y).det) (hD : ∀ a b,DifferentiableAt ℝ (fun z=>h z a b) y)
    (hS : ∀ᶠ z in 𝓝 y,(h z).transpose=h z)
    (hρ : ∀ᶠ z in 𝓝 y,actualHorizontalChartDensity h z≠0)
    (cD : ∀ i,DifferentiableAt ℝ (fun z=>c z i) y)
    (hA : ∀ k : Ix3,ContDiffAt ℝ (1+1) (fun z=>α z k) y)
    (same : c=ᶠ[𝓝 y] actualHorizontalCurvatureVector (actualHorizontalChartDensity h) α) :
    actualHorizontalIntrinsicDivergence h c y=0 := by
  let ρ := actualHorizontalChartDensity h
  have B := actualHorizontalCurvature_density_divergence_zero ρ α y hρ hA
  have E (i : Ix3) : (fun z=>ρ z*c z i)=ᶠ[𝓝 y]
    (fun z=>ρ z*actualHorizontalCurvatureVector ρ α z i) :=
    same.mono (fun z h=>congrArg (fun q : Tangent=>ρ z*q i) h)
  have C : horizontalDensitizedDivergence ρ c y=0 := by
    unfold horizontalDensitizedDivergence at B ⊢
    simp_rw [(E _).fderiv_eq]
    exact B
  rwa [actual_horizontal_weak_density_is_true_intrinsic_divergence h c y det hD hS cD] at C

theorem actual_horizontal_Maxwell_intrinsic_divergence_from_same_closed_twoform
    (B : Cov2) (x Y : SpaceTimeModel) (π : SpaceTimeModel→L[ℝ]SpaceModel)
    (e : Ix3→SpaceTimeModel→SpaceTimeModel) (Ω : Ix3→Ix3→ℝ)
    (h : SpatialCov2) (V : SpaceModel→Tangent) (c : Tangent)
    (f : SpaceModel→ℝ) (σ : ℝ) (hs : σ=1 ∨ σ= -1)
    (hdet : 0<(h (π x)).det)
    (hD : ∀ a b,DifferentiableAt ℝ (fun z=>h z a b) (π x))
    (hS : ∀ᶠ z in 𝓝 (π x),(h z).transpose=h z)
    (vD : ∀ i,DifferentiableAt ℝ (fun z=>V z i) (π x))
    (hE : ∀ i,DifferentiableAt ℝ (e i) x)
    (hB : DifferentiableAt ℝ (chartB B) x)
    (hSkew : ∀ u v,chartB B x u v= -chartB B x v u)
    (hClosed : ∀ i j k,exteriorDerivative B x i j k=0)
    (hπ : ∀ i,π (e i x)=horizontalSpatialAxis i)
    (hBracket : ∀ i j,chartTrueFieldBracket (e i) (e j) x=Ω i j • Y)
    (hCov : ∀ i,chartB B x Y (e i x)=fderiv ℝ f (π x) (horizontalSpatialAxis i))
    (hDens : ∀ i,(fun y=>chartB B y (e (horizontalCyclicFirst i) y)
      (e (horizontalCyclicSecond i) y))=ᶠ[𝓝 x] fun y=>σ*(actualHorizontalChartDensity h (π y)*V (π y) i))
    (same : ∀ i,c i=σ*horizontalCurvatureDensityRead (actualHorizontalChartDensity h (π x)) Ω i) :
    actualHorizontalIntrinsicDivergence h V (π x)=
      dot3 c (actualNativeScalarAxisDifferential f (π x)) := by
  let ρ := actualHorizontalChartDensity h
  have dρ (i : Ix3) : DifferentiableAt ℝ (fun y=>ρ y*V y i) (π x) :=
    ((actualHorizontal_density_chart_partial h (π x) i hdet hD).1).mul (vD i)
  have C := actualHorizontalMaxwell_divergence_same_density B x Y π e Ω ρ V f σ hs
    (Real.sqrt_pos.mpr hdet).ne' hE hB hSkew hClosed hπ hBracket hCov dρ hDens
  rw [actual_horizontal_weak_density_is_true_intrinsic_divergence h V (π x) hdet hD hS vD] at C
  rw [C]
  rw [Fin.sum_univ_three]
  simp only [ρ,dot3,actualNativeScalarAxisDifferential,normCutSpatialPartial,same,
    actualHorizontal_axes_same_as_intrinsic]
  ring

theorem actual_native_intrinsic_divergence_sub
    (h : SpatialCov2) (A B : SpaceModel→Tangent) (x : SpaceModel)
    (hA : ∀ i,DifferentiableAt ℝ (fun y=>A y i) x)
    (hB : ∀ i,DifferentiableAt ℝ (fun y=>B y i) x) :
    actualHorizontalIntrinsicDivergence h (fun y=>A y-B y) x=
      actualHorizontalIntrinsicDivergence h A x-actualHorizontalIntrinsicDivergence h B x := by
  unfold actualHorizontalIntrinsicDivergence
  simp only [Pi.sub_apply,actual_native_scalar_axis_sub _ (hA _) (hB _),mul_sub,Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem actual_true_paired_EStar_divergence_reads_same_E_b_c
    (h : SpatialCov2) (E c : SpaceModel→Tangent) (b : SpaceModel→ℝ) (x : SpaceModel)
    (eD : ∀ i,DifferentiableAt ℝ (fun y=>E y i) x)
    (cD : ∀ i,DifferentiableAt ℝ (fun y=>c y i) x)
    (bD : DifferentiableAt ℝ b x) :
    actualHorizontalIntrinsicDivergence h (fun y=>E y-(b y/2) • c y) x=
      actualHorizontalIntrinsicDivergence h E x-
        (dot3 (actualNativeScalarAxisDifferential b x) (c x)+
          b x*actualHorizontalIntrinsicDivergence h c x)/2 := by
  have b₂ : DifferentiableAt ℝ (fun y=>b y/2) x := by
    have e : (fun y=>b y/2)=b*(fun _ : SpaceModel=>(2:ℝ)⁻¹) := by
      funext y
      rfl
    rw [e]
    exact bD.mul (differentiableAt_const _)
  have F (i : Ix3) : DifferentiableAt ℝ (fun y=>((b y/2) • c y) i) x := b₂.mul (cD i)
  rw [actual_native_intrinsic_divergence_sub h E _ x eD F,
    actual_native_intrinsic_divergence_smul h (fun y=>b y/2) c x b₂ cD]
  have D (i : Ix3) : normCutSpatialPartial (fun y=>b y/2) x i=normCutSpatialPartial b x i/2 := by
    have b0 : (fun y=>b y/2)=(fun y=>(2:ℝ)⁻¹*b y) := by funext y; ring
    rw [b0]
    have v := (bD.hasFDerivAt.const_mul ((2:ℝ)⁻¹)).fderiv
    unfold normCutSpatialPartial
    rw [v]
    change (2:ℝ)⁻¹*(fderiv ℝ b x) (endUnitAxis i)=(fderiv ℝ b x) (endUnitAxis i)/2
    ring
  simp only [dot,dot3,actualNativeScalarAxisDifferential,D]
  ring

#print axioms actual_horizontal_curvature_true_intrinsic_divergence_zero
#print axioms actual_horizontal_Maxwell_intrinsic_divergence_from_same_closed_twoform
#print axioms actual_true_paired_EStar_divergence_reads_same_E_b_c
end
end EMClassification.Tod3.SwitchedFlux