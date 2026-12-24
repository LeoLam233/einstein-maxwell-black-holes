import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4

/-! The original harmonic time removes the divergence of the same
shift one-form in the end equation. The source of the height equation
therefore contains a derivative of ζ, not a derivative of θ. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphOuterWeightedGradient (γ : SpatialCov2) (v : SpaceModel→ℝ)
    (x : SpaceModel) (i : Ix3) : ℝ :=
  ∑ j : Ix3,(γ x)⁻¹ i j * normCutSpatialPartial v x j

def actualGraphOuterRaisedShift (γ : SpatialCov2) (θ : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (i : Ix3) : ℝ :=
  ∑ j : Ix3,(γ x)⁻¹ i j*θ x j

theorem actualGraph_outer_remove_harmonic_shift_divergence
    (γ : SpatialCov2) (v ζ : SpaceModel→ℝ) (θ : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (ζ₀ : 0<ζ x) (ζd : DifferentiableAt ℝ ζ x)
    (U := actualGraphOuterWeightedGradient γ v) (B := actualGraphOuterRaisedShift γ θ)
    (uD : ∀ i,DifferentiableAt ℝ (fun y=>U y i) x) (bD : ∀ i,DifferentiableAt ℝ (fun y=>B y i) x)
    (hH : actualHorizontalIntrinsicDivergence γ B x=0)
    (hC : actualHorizontalIntrinsicDivergence γ (fun y i=>ζ y*(U y i+B y i)) x=0) :
    actualHorizontalIntrinsicDivergence γ U x=
      -(∑ i : Ix3,(normCutSpatialPartial ζ x i/ζ x)*(U x i+B x i)) := by
  have e (i : Ix3) : normCutSpatialPartial (fun y=>ζ y*(U y i+B y i)) x i=
      ζ x*(normCutSpatialPartial (fun y=>U y i) x i+normCutSpatialPartial (fun y=>B y i) x i)+
        normCutSpatialPartial ζ x i*(U x i+B x i) := by
    unfold normCutSpatialPartial
    rw [show (fun y=>ζ y*(U y i+B y i))=ζ*((fun y=>U y i)+(fun y=>B y i)) from rfl,
      fderiv_mul ζd ((uD i).add (bD i)),_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
      smul_eq_mul,smul_eq_mul,fderiv_add (uD i) (bD i),_root_.add_apply,Pi.add_apply]
    ring
  have R : actualHorizontalIntrinsicDivergence γ (fun y i=>ζ y*(U y i+B y i)) x=
      ζ x*(actualHorizontalIntrinsicDivergence γ U x+actualHorizontalIntrinsicDivergence γ B x)+
        ∑ i : Ix3,normCutSpatialPartial ζ x i*(U x i+B x i) := by
    let q := fun i j=>normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) i
    let du := fun i=>normCutSpatialPartial (fun y=>U y i) x i+
      ∑ j : Ix3,q i j*U x j
    let db := fun i=>normCutSpatialPartial (fun y=>B y i) x i+
      ∑ j : Ix3,q i j*B x j
    have Q (i : Ix3) :
        (∑ j : Ix3,q i j*(ζ x*(U x j+B x j)))=
          ζ x*((∑ j : Ix3,q i j*U x j)+(∑ j : Ix3,q i j*B x j)) := by
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      _ = ∑ i : Ix3,(ζ x*(du i+db i)+normCutSpatialPartial ζ x i*(U x i+B x i)) := by
        unfold actualHorizontalIntrinsicDivergence
        apply Finset.sum_congr rfl
        intro i _
        rw [e i]
        change _+(∑ j : Ix3,q i j*(ζ x*(U x j+B x j)))=_
        rw [Q i]
        dsimp only [du,db]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib]
        rfl
  rw [hC,hH,add_zero] at R
  have H : (∑ i : Ix3,(normCutSpatialPartial ζ x i/ζ x)*(U x i+B x i))=
      (∑ i : Ix3,normCutSpatialPartial ζ x i*(U x i+B x i))/ζ x := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [H,←neg_div]
  exact (eq_div_iff ζ₀.ne').mpr (by linarith only [R])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_remove_harmonic_shift_divergence
