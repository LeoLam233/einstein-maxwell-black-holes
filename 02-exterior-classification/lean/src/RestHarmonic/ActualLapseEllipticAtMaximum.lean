import integration_tod3.RestActualLapseAtMaximumHessian
import integration_tod3.SpinActualPositiveOrthonormalFrame

/-! At an interior local maximum the actual positive spatial
elliptic principal part has the correct sign. The true Hessian
is contracted with a real Cholesky frame of the actual positive
principal coefficient; the actual drift vanishes at the maximum. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

def restMassLapseWrittenOperator
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : SpaceModel→Ix3→ℝ)
    (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  (∑ i : Ix3,∑ j : Ix3,A x i j*restMassLapseSpatialSecond u x i j)+
    ∑ j : Ix3,b x j*normCutSpatialPartial u x j

theorem rest_mass_actual_spatial_second_slot_reads_true_hessian
    (u : SpaceModel→ℝ) (x : SpaceModel) (U : ContDiffAt ℝ ∞ u x) (i j : Ix3) :
    restMassLapseSpatialSecond u x i j=fderiv ℝ (fderiv ℝ u) x (endUnitAxis i) (endUnitAxis j) := by
  have C := ((U.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜:=ℝ) (endUnitAxis j) x)
  unfold restMassLapseSpatialSecond normCutSpatialPartial
  change fderiv ℝ (fun y=>fderiv ℝ u y (endUnitAxis j)) x (endUnitAxis i)=_
  rw [C.fderiv]
  simp

theorem rest_mass_actual_written_elliptic_operator_nonpositive_at_local_max
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : SpaceModel→Ix3→ℝ)
    (u : SpaceModel→ℝ) (x : SpaceModel) (U : ContDiffAt ℝ ∞ u x)
    (hmax : IsLocalMax u x) (sym : ∀ i j,A x i j=A x j i)
    (pos : ∀ a : Ix3→ℝ,a≠0→0<spinPhysicalQuadratic (A x) a) :
    restMassLapseWrittenOperator A b u x≤0 := by
  let B := actualSpinCoframe (A x)
  let H := fderiv ℝ (fderiv ℝ u) x
  let r := fun k : Ix3=> (WithLp.toLp 2 (fun i=>B k i):SpaceModel)
  have G : B.transpose*B=A x := (actual_spin_coframe_gram_positive _ sym pos).1
  have q (k : Ix3) : H (r k) (r k)≤0 :=
    rest_mass_actual_directional_hessian_nonpositive_at_local_max u x (r k) U hmax
  have L (k : Ix3) : H (r k) (r k)=
      ∑ i : Ix3,∑ j : Ix3,B k i*B k j*H (endUnitAxis i) (endUnitAxis j) := by
    have E : r k=∑ i : Ix3,B k i • endUnitAxis i := (sum_smul_endUnitAxis (r k)).symm
    let J : SpaceModel→L[ℝ]ℝ := (ContinuousLinearMap.apply ℝ ℝ (r k)).comp H
    have E₁ : H (r k) (r k)=∑ i : Ix3,B k i*H (endUnitAxis i) (r k) := by
      have Q := congrArg J E
      simp only [map_sum,map_smul,smul_eq_mul] at Q
      exact Q
    have E₂ (i : Ix3) :
        H (endUnitAxis i) (r k)=∑ j : Ix3,B k j*H (endUnitAxis i) (endUnitAxis j) := by
      have Q := congrArg (H (endUnitAxis i)) E
      simp only [map_sum,map_smul,smul_eq_mul] at Q
      exact Q
    rw [E₁]
    simp_rw [E₂,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  have P : (∑ i : Ix3,∑ j : Ix3,A x i j*restMassLapseSpatialSecond u x i j)=
      ∑ k : Ix3,H (r k) (r k) := by
    simp_rw [rest_mass_actual_spatial_second_slot_reads_true_hessian u x U,L]
    rw [←G]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    calc
      _=∑ i : Ix3,∑ k : Ix3,∑ j : Ix3,B k i*B k j*H (endUnitAxis i) (endUnitAxis j) :=
        Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
      _=_ := Finset.sum_comm
  have Du (j : Ix3) : normCutSpatialPartial u x j=0 := by
    unfold normCutSpatialPartial
    rw [hmax.fderiv_eq_zero]
    rfl
  unfold restMassLapseWrittenOperator
  rw [P]
  simp only [Du,mul_zero,Finset.sum_const_zero,add_zero]
  exact Finset.sum_nonpos (fun k _=>q k)

#print axioms rest_mass_actual_spatial_second_slot_reads_true_hessian
#print axioms rest_mass_actual_written_elliptic_operator_nonpositive_at_local_max
end
end EMClassification.Tod3.RestHarmonic
