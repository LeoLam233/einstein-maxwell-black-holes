import TOD6_OTHER_END_ACTUAL_WRITTEN_PRESSURE_SAME_METRIC_UNIT_VECTOR_R2
import TOD6_OTHER_END_ACTUAL_NORMALIZED_WRITTEN_CUT_SLOTS_C1
open Set Filter Matrix
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace EMClassification
noncomputable section

def otherEndWrittenRaisedConormal (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (x : SpaceModel) : SpaceModel :=
  WithLp.toLp 2 (I x *ᵥ fun j : Ix3 => fderiv ℝ f x (endUnitAxis j))

def otherEndWrittenConormalLength (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (x : SpaceModel) : ℝ :=
  Real.sqrt (fderiv ℝ f x (otherEndWrittenRaisedConormal I f x))

def otherEndWrittenUnitConormal (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (x : SpaceModel) : SpaceModel :=
  (otherEndWrittenConormalLength I f x)⁻¹ • otherEndWrittenRaisedConormal I f x

/-- Raising and normalizing the actual cut conormal is intrinsic to the
same metric inverse. Its metric-unit length and its unsigned norm
denominator are exact, rather than asymptotic replacements. -/
theorem other_end_actual_raised_conormal_unit_same_metric
    (h : Matrix Ix3 Ix3 ℝ) (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (x : SpaceModel)
    (hDet : IsUnit h.det) (hI : I x = h⁻¹)
    (hPos : ∀ v : SpaceModel, v ≠ 0 → 0 < endMatrixPair h v v)
    (hD : fderiv ℝ f x ≠ 0) :
    let v := otherEndWrittenUnitConormal I f x
    let κ := otherEndWrittenConormalLength I f x
    0 < κ ∧ endMatrixPair h v v = 1 ∧
      ∀ w : SpaceModel, fderiv ℝ f x w = κ * endMatrixPair h w v := by
  intro v κ
  let d := fderiv ℝ f x
  let q := otherEndWrittenRaisedConormal I f x
  let D : Ix3 → ℝ := fun i => d (endUnitAxis i)
  have hVec : h *ᵥ (fun j : Ix3 => q j) = D := by
    change h *ᵥ (I x *ᵥ D) = D
    rw [hI,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv h hDet,Matrix.one_mulVec]
  have hd (w : SpaceModel) : d w = ∑ i : Ix3, w i * D i := by
    have h := congrArg d (sum_smul_endUnitAxis w)
    simpa only [map_sum,map_smul,smul_eq_mul,D] using h.symm
  have hLow (w : SpaceModel) : endMatrixPair h w q = d w := by
    rw [hd w,←hVec]
    unfold endMatrixPair Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hq : q ≠ 0 := by
    intro hz
    apply hD
    ext w
    change d w = 0
    rw [←hLow,hz]
    simp [endMatrixPair]
  have hp : 0 < d q := (hLow q) ▸ hPos q hq
  have hκ : 0 < κ := Real.sqrt_pos.2 hp
  have hκ₂ : κ^2 = d q := Real.sq_sqrt hp.le
  have hLin (w : SpaceModel) (a : ℝ) : endMatrixPair h w (a • q) = a * endMatrixPair h w q := by
    unfold endMatrixPair
    simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hLin' (w : SpaceModel) (a : ℝ) : endMatrixPair h (a • q) w = a * endMatrixPair h q w := by
    unfold endMatrixPair
    simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨hκ,?_,?_⟩
  · change endMatrixPair h (κ⁻¹ • q) (κ⁻¹ • q) = 1
    rw [hLin',hLin,hLow,←hκ₂]
    field_simp [hκ.ne']
  · intro w
    change d w = κ * endMatrixPair h w (κ⁻¹ • q)
    rw [hLin,hLow,←mul_assoc,mul_inv_cancel₀ hκ.ne',one_mul]

end
end EMClassification
#print axioms EMClassification.other_end_actual_raised_conormal_unit_same_metric
