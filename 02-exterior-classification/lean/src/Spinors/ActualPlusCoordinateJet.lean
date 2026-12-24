import integration_tod3.SpinActualNativeNormalizedPlusPrice
import integration_tod3.SpinActualPhysicalDiracScalarSystem

/-! This is the actual coordinate derivative needed in the
cube discretization. The vanishing connection defect is first
read in the same orthonormal spin frame, then returned to the
actual Christoffel chart and its four real components. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry SpinRegularization
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

def actualNativePlusCoordinateLower (h : SpatialCov2) (x : SpaceModel) (E : Tangent)
    (i : Ix3) : Spin→ₗ[ℝ] Spin :=
  -(actualNativeSpinLiftLinear (actualNativeSpinFrameGamma h x i))-
    (1/2:ℝ) • (actualNativeCliffordOnSpin E).comp
      (actualNativeCliffordOnSpin (fun a=>actualSpinCoframe (h x) a i))

def actualNativePlusCoordinateError (h : SpatialCov2) (x : SpaceModel)
    (R : Ix3→Spin) (i : Ix3) : Spin :=
  ∑ a : Ix3,actualSpinCoframe (h x) a i • R a

theorem actual_native_coordinate_spin_cov_from_one_orthonormal_jet
    (h : SpatialCov2) (x : SpaceModel) (q : SpaceModel→Spin) (i : Ix3)
    (sy : ∀ a b,h x a b=h x b a)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    (∑ a : Ix3,actualSpinCoframe (h x) a i • actualNativeOrthoSpinFirst h q x a)=
      actualNativeSpinCov h i q x := by
  let C := actualSpinCoframe (h x)
  let F := actualSpinFrame (h x)
  let V := fun j : Ix3=>actualNativeSpinCov h j q x
  have In : F*C=1 := (actual_spin_coframe_dual_exact _ sy po).2
  change (∑ a : Ix3,C a i • (∑ j : Ix3,F j a • V j))=V i
  calc
    _=(∑ a : Ix3,∑ j : Ix3,(F j a*C a i) • V j) := by
      simp only [Finset.smul_sum,smul_smul,mul_comm]
    _=(∑ j : Ix3,∑ a : Ix3,(F j a*C a i) • V j) := Finset.sum_comm
    _=(∑ j : Ix3,(1:SpinRealMatrix) j i • V j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.sum_smul]
      congr 1
      exact congrFun (congrFun In j) i
    _=_ := by simp [Matrix.one_apply]

theorem actual_native_normalized_plus_reads_true_coordinate_Dq
    (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ)
    (x : SpaceModel) (E : Tangent) (i : Ix3)
    (sy : ∀ a b,h x a b=h x b a)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    let q := fun y=>normalizedSpin (actualNativeRegSpinF z τ y) (z y)
    let plus := actualNativeNormalizedPlusJet h z τ x E
    actualNativeSpinPartial i q x=
      actualNativePlusCoordinateLower h x E i (q x)+actualNativePlusCoordinateError h x plus i := by
  intro q plus
  let C := actualSpinCoframe (h x)
  let K := fun a : Ix3=>clV E (cl a (q x))
  have ortho := actual_native_coordinate_spin_cov_from_one_orthonormal_jet h x q i sy po
  have Ecl : ∑ a : Ix3,C a i • K a=clV E (clV (fun a=>C a i) (q x)) := by
    change _=actualNativeCliffordOnSpin E (clV (fun a=>C a i) (q x))
    rw [actual_native_Clifford_basis_real_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact (map_smul (actualNativeCliffordOnSpin E) (C a i) (cl a (q x))).symm
  have scalar (w : Spin) : (1/2:ℂ) • w=(1/2:ℝ) • w := by
    funext a
    simp
  have P : actualNativePlusCoordinateError h x plus i=
      actualNativeSpinCov h i q x+(1/2:ℝ) • clV E (clV (fun a=>C a i) (q x)) := by
    change (∑ a : Ix3,C a i • (actualNativeOrthoSpinFirst h q x a+(1/2:ℂ) • K a))=_
    simp_rw [scalar,smul_add,smul_comm _ (1/2:ℝ)]
    rw [Finset.sum_add_distrib,←Finset.smul_sum,ortho,Ecl]
  rw [P]
  change _=-writtenSpinConnection (actualNativeSpinFrameGamma h x i) (q x)-
    (1/2:ℝ) • clV E (clV (fun a=>C a i) (q x))+
    (actualNativeSpinCov h i q x+(1/2:ℝ) • clV E (clV (fun a=>C a i) (q x)))
  unfold actualNativeSpinCov
  abel

theorem actual_spin_components_sum_squares (z : Spin) :
    (∑ a : SpinRealSlot,(readSpinRealSlot z a)^2)=sqSpin z := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_succ,readSpinRealSlot,sqSpin,hRe]
  ring

def actualReadSpinRealSlotLinear (a : SpinRealSlot) : Spin→ₗ[ℝ] ℝ where
  toFun := fun z=>readSpinRealSlot z a
  map_add' u v := by
    rcases a with ⟨i,b⟩
    cases b <;> simp [readSpinRealSlot]
  map_smul' c v := by
    rcases a with ⟨i,b⟩
    cases b <;> simp [readSpinRealSlot]

theorem actual_native_real_spin_endomorphism_matrix (A : Spin→ₗ[ℝ] Spin) (z : Spin)
    (a : SpinRealSlot) :
    readSpinRealSlot (A z) a=
      ∑ b : SpinRealSlot,readSpinRealSlot (A (spinRealSlotTest b)) a*readSpinRealSlot z b := by
  have B : ∑ b : SpinRealSlot,readSpinRealSlot z b • spinRealSlotTest b=z := by
    funext i
    fin_cases i <;> apply Complex.ext <;>
      simp [Fintype.sum_prod_type,Fin.sum_univ_succ,readSpinRealSlot,spinRealSlotTest]
  let R := actualReadSpinRealSlotLinear a
  change R (A z)=_
  calc
    _=R (A (∑ b : SpinRealSlot,readSpinRealSlot z b • spinRealSlotTest b)) := by rw [B]
    _=_ := by
      rw [map_sum,map_sum]
      simp only [map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl (fun b _=>mul_comm _ _)

#print axioms actual_native_coordinate_spin_cov_from_one_orthonormal_jet
#print axioms actual_native_normalized_plus_reads_true_coordinate_Dq
#print axioms actual_spin_components_sum_squares
#print axioms actual_native_real_spin_endomorphism_matrix
end
end EMClassification.Tod3.SpinClifford
