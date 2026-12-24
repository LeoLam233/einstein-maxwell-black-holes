import integration_tod3.SpinActualNativeMetricCompatibility
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! Spatial primitives for geometric coframe rows in genuine Euclidean cuts. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpatialRow (B : Matrix Ix3 Ix3 ℝ) (a : Ix3) : SpaceModel→L[ℝ]ℝ :=
  ∑ j : Ix3,B a j • PiLp.proj 2 (fun _ : Ix3=>ℝ) j

theorem actual_native_spatial_row_axis (B : Matrix Ix3 Ix3 ℝ) (a j : Ix3) :
    actualNativeSpatialRow B a (endUnitAxis j)=B a j := by
  have b (k : Ix3) :
      (show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) k) (endUnitAxis j)=
        if j=k then (1:ℝ) else 0 := rfl
  simp only [actualNativeSpatialRow,sum_apply,smul_apply,smul_eq_mul,b,
    mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem actual_native_spatial_row_differentiableOn (B : SpatialCov2) (a : Ix3)
    (U : Set SpaceModel) (H : ∀ j,DifferentiableOn ℝ (fun y=>B y a j) U) :
    DifferentiableOn ℝ (fun y=>actualNativeSpatialRow (B y) a) U := by
  unfold actualNativeSpatialRow
  exact DifferentiableOn.fun_sum (fun j _=>(H j).smul_const _)

theorem actual_native_spatial_oneDerivative_symm
    (A : SpaceModel→SpaceModel→L[ℝ]ℝ) (x : SpaceModel)
    (hA : DifferentiableAt ℝ A x)
    (curl : ∀ i j : Ix3,
      normCutSpatialPartial (fun y=>A y (endUnitAxis j)) x i=
        normCutSpatialPartial (fun y=>A y (endUnitAxis i)) x j)
    (u v : SpaceModel) :
    fderiv ℝ A x u v=fderiv ℝ A x v u := by
  let C := fderiv ℝ A x
  have d (i j : Ix3) :
      normCutSpatialPartial (fun y=>A y (endUnitAxis j)) x i=C (endUnitAxis i) (endUnitAxis j) :=
    congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D (endUnitAxis i))
      ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis j)).hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  have axes (i j : Ix3) : C (endUnitAxis i) (endUnitAxis j)=C (endUnitAxis j) (endUnitAxis i) := by
    rw [←d i j,←d j i]
    exact curl i j
  have decom (w z : SpaceModel) :
      C w z=∑ i : Ix3,∑ j : Ix3,w i*(z j*C (endUnitAxis i) (endUnitAxis j)) := by
    calc
      _=C (∑ i,w i • endUnitAxis i) (∑ j,z j • endUnitAxis j) :=
        congrArg₂ (fun (q r : SpaceModel)=>C q r)
          (sum_smul_endUnitAxis w).symm (sum_smul_endUnitAxis z).symm
      _=_ := by
        simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  change C u v=C v u
  rw [decom u v,decom v u,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [axes i j]
  ring

theorem actual_native_spatial_coframe_poincare
    (B : SpatialCov2) (a : Ix3) (U : Set SpaceModel) (O : IsOpen U) (V : Convex ℝ U)
    (D : ∀ j,DifferentiableOn ℝ (fun y=>B y a j) U)
    (C : ∀ x∈U,∀ i j,normCutSpatialPartial (fun y=>B y a j) x i=
      normCutSpatialPartial (fun y=>B y a i) x j) :
    ∃ f : SpaceModel→ℝ,∀ x∈U,HasFDerivAt f (actualNativeSpatialRow (B x) a) x := by
  let A := fun y=>actualNativeSpatialRow (B y) a
  have AD : DifferentiableOn ℝ A U := actual_native_spatial_row_differentiableOn B a U D
  exact V.exists_forall_hasFDerivAt_of_fderiv_symmetric O AD
    (fun x hx u v=>actual_native_spatial_oneDerivative_symm A x
      ((AD x hx).differentiableAt (O.mem_nhds hx))
      (fun i j=>by simpa only [A,actual_native_spatial_row_axis] using C x hx i j) u v)

theorem actual_native_spatial_christoffel_torsion_free
    (h : SpatialCov2) (x : SpaceModel)
    (s : ∀ᶠ y in 𝓝 x,∀ i j,h y i j=h y j i) (i j k : Ix3) :
    actualNativeSpinGamma h i x k j=actualNativeSpinGamma h j x k i := by
  unfold actualNativeSpinGamma
  rw [norm_original_true_spatial_Christoffel_axes,norm_original_true_spatial_Christoffel_axes]
  apply Finset.sum_congr rfl
  intro a _
  have e : (fun y=>h y i j)=ᶠ[𝓝 x](fun y=>h y j i) := s.mono (fun y hy=>hy i j)
  have H : normCutSpatialPartial (fun y=>h y i j) x a=
      normCutSpatialPartial (fun y=>h y j i) x a :=
    congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis a)) e.fderiv_eq
  rw [H]
  ring

#print axioms actual_native_spatial_row_axis
#print axioms actual_native_spatial_coframe_poincare
#print axioms actual_native_spatial_christoffel_torsion_free
end
end EMClassification.Tod3.SpinClifford
