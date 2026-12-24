import TOD4_HORIZONTAL_MAXWELL_MOVING_EXTERIOR_R4
import TOD4_HORIZONTAL_CURVATURE_FROM_PRIMITIVE_R3

/-! C30R (hdiv): read the genuine Maxwell equation as a horizontal
density divergence, with its stationary vertical bracket source.
The two signs are for the original F and its one actual dual. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology BigOperators ContDiff
noncomputable section

def horizontalCyclicFirst : Ix3 → Ix3 := ![1,2,0]
def horizontalCyclicSecond : Ix3 → Ix3 := ![2,0,1]

def horizontalDensitizedDivergence
    (ρ : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ) (q : SpaceModel) : ℝ :=
  (∑ i : Ix3, fderiv ℝ (fun y => ρ y*V y i) q (horizontalSpatialAxis i))/ρ q

def horizontalCurvatureDensityRead (ρ : ℝ) (Ω : Ix3→Ix3→ℝ) : Ix3→ℝ :=
  fun i => Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i) / ρ

theorem actualHorizontalBasic_read_direction
    (π : SpaceTimeModel →L[ℝ] SpaceModel) (f : SpaceTimeModel→ℝ) (b : SpaceModel→ℝ)
    (x U : SpaceTimeModel) (hEq : f=ᶠ[𝓝 x] b ∘ π) (hB : DifferentiableAt ℝ b (π x)) :
    fderiv ℝ f x U = fderiv ℝ b (π x) (π U) := by
  rw [hEq.fderiv_eq,(hB.hasFDerivAt.comp x π.hasFDerivAt).fderiv]
  rfl

theorem actualHorizontalMaxwell_divergence_same_density
    (B : Cov2) (x Y : SpaceTimeModel) (π : SpaceTimeModel →L[ℝ] SpaceModel)
    (e : Ix3→SpaceTimeModel→SpaceTimeModel)
    (Ω : Ix3→Ix3→ℝ) (ρ : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ)
    (f : SpaceModel→ℝ) (σ : ℝ) (hs : σ=1 ∨ σ= -1) (_hρ : ρ (π x)≠0)
    (hE : ∀ i,DifferentiableAt ℝ (e i) x)
    (hB : DifferentiableAt ℝ (chartB B) x)
    (hSkew : ∀ u v,chartB B x u v= -chartB B x v u)
    (hClosed : ∀ i j k,exteriorDerivative B x i j k=0)
    (hπ : ∀ i,π (e i x)=horizontalSpatialAxis i)
    (hBracket : ∀ i j,chartTrueFieldBracket (e i) (e j) x=Ω i j • Y)
    (hCov : ∀ i,chartB B x Y (e i x)=fderiv ℝ f (π x) (horizontalSpatialAxis i))
    (hV : ∀ i,DifferentiableAt ℝ (fun y => ρ y*V y i) (π x))
    (hDens : ∀ i, (fun y => chartB B y (e (horizontalCyclicFirst i) y)
      (e (horizontalCyclicSecond i) y)) =ᶠ[𝓝 x] fun y => σ*(ρ (π y)*V (π y) i)) :
    horizontalDensitizedDivergence ρ V (π x) =
      σ * ∑ i : Ix3, horizontalCurvatureDensityRead (ρ (π x)) Ω i *
        fderiv ℝ f (π x) (horizontalSpatialAxis i) := by
  let z := π x
  have hd (i : Ix3) :
      chartFieldPairDeriv B (e i) (e (horizontalCyclicFirst i)) (e (horizontalCyclicSecond i)) x =
        σ * fderiv ℝ (fun y => ρ y*V y i) z (horizontalSpatialAxis i) := by
    unfold chartFieldPairDeriv
    have he : (fun y => chartB B y (e (horizontalCyclicFirst i) y) (e (horizontalCyclicSecond i) y))
        =ᶠ[𝓝 x] (fun y => σ*(ρ y*V y i)) ∘ π := hDens i
    rw [actualHorizontalBasic_read_direction π _ _ x (e i x) he ((hV i).const_mul σ),hπ]
    have df := congrArg (fun A : SpaceModel →L[ℝ] ℝ => A (horizontalSpatialAxis i))
      ((hV i).hasFDerivAt.const_mul σ).fderiv
    exact df
  have h0 := actualMovingTwo_horizontal_source B x Y (e 0) (e 1) (e 2)
    hB (hE 0) (hE 1) (hE 2) hClosed hSkew (Ω 1 2) (Ω 2 0) (Ω 0 1)
    (hBracket 0 1) (hBracket 1 2) (hBracket 2 0)
  have r0 : chartFieldPairDeriv B (e 0) (e 1) (e 2) x =
      σ * fderiv ℝ (fun y => ρ y*V y 0) z (horizontalSpatialAxis 0) := hd 0
  have r1 : chartFieldPairDeriv B (e 1) (e 2) (e 0) x =
      σ * fderiv ℝ (fun y => ρ y*V y 1) z (horizontalSpatialAxis 1) := hd 1
  have r2 : chartFieldPairDeriv B (e 2) (e 0) (e 1) x =
      σ * fderiv ℝ (fun y => ρ y*V y 2) z (horizontalSpatialAxis 2) := hd 2
  rw [r0,r1,r2,hCov 0,hCov 1,hCov 2] at h0
  unfold horizontalDensitizedDivergence horizontalCurvatureDensityRead
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  let U := fun i : Ix3 => fderiv ℝ (fun y => ρ y*V y i) z (horizontalSpatialAxis i)
  let W := fun i : Ix3 => fderiv ℝ f z (horizontalSpatialAxis i)
  change (U 0+(U 1+U 2))/ρ z = σ*((Ω 1 2/ρ z)*W 0 + ((Ω 2 0/ρ z)*W 1 + (Ω 0 1/ρ z)*W 2))
  change σ*U 0+σ*U 1+σ*U 2 = Ω 1 2*W 0+Ω 2 0*W 1+Ω 0 1*W 2 at h0
  have hh : U 0+(U 1+U 2) = σ*(Ω 1 2*W 0+(Ω 2 0*W 1+Ω 0 1*W 2)) := by
    rcases hs with h | h <;> rw [h] at h0 ⊢ <;> linarith only [h0]
  rw [hh]
  field_simp


end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontalBasic_read_direction
#print axioms EMClassification.Tod4.actualHorizontalMaxwell_divergence_same_density