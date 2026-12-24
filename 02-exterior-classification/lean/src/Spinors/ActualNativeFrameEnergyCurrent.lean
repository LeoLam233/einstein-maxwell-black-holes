import integration_tod3.SpinActualNativeArbitraryNormCurrent

/-! The frame norm gradient and Dirac current are the same
actual coordinate currents used in Stokes. This is the exact
frame-to-chart density conversion for the C30R weighted test. -/
namespace EMClassification.Tod3.SpinClifford
open scoped ContDiff BigOperators
noncomputable section

def actualNativeFrameCovector (h : SpatialCov2) (x : SpaceModel) (p : Tangent) : Tangent :=
  (actualSpinFrame (h x)).transpose.mulVec p

theorem actual_native_Clifford_basis_real_sum (v : Tangent) (z : Spin) :
    clV v z=∑ a : Ix3,v a • cl a z := by
  have one : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have two : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  funext a
  fin_cases a <;> apply Complex.ext <;>
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,one,two,add_zero] <;>
    spin_components

theorem actual_native_frame_covector_dot_pull
    (h : SpatialCov2) (x : SpaceModel) (p w : Tangent) :
    dot (actualNativeFrameCovector h x p) w=
      ∑ i : Ix3,p i*(actualSpinFrame (h x)).mulVec w i := by
  have one : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have two : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  unfold actualNativeFrameCovector
  simp only [dot,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_succ,
    Fin.sum_univ_zero,one,two,add_zero]
  ring

theorem actual_native_ortho_norm_covector
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    actualNativeFrameCovector h x (fun j=>normCutSpatialPartial (fun y=>sqSpin (z y)) x j)=
      normJet (z x) (actualNativeOrthoSpinFirst h z x) := by
  let F := actualSpinFrame (h x)
  let V := fun i=>actualNativeSpinCov h i z x
  let L := actualNativeRealSpinPairLeft (z x)
  funext a
  change (∑ j : Ix3,F j a*normCutSpatialPartial (fun y=>sqSpin (z y)) x j)=
    2*L (∑ j : Ix3,F j a • V j)
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul]
  change F j a*normCutSpatialPartial (fun y=>sqSpin (z y)) x j=2*(F j a*hRe (V j) (z x))
  rw [actual_native_spin_cov_norm_trace h z x zd j]
  ring

theorem actual_native_frame_norm_gradient_read
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel)
    (sy : ∀ a b,h x a b=h x b a) (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    actualNativeSpinGradU h z x=(actualSpinFrame (h x)).mulVec
      (normJet (z x) (actualNativeOrthoSpinFirst h z x)) := by
  rw [←actual_native_ortho_norm_covector h z x zd]
  unfold actualNativeSpinGradU actualNativeFrameCovector
  rw [actual_native_spin_h_inverse_same_frame (h x) sy po,Matrix.mulVec_mulVec]

theorem actual_native_frame_Dirac_current_read
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel) :
    actualNativeSpinB h z x=(actualSpinFrame (h x)).mulVec
      (diracCurrent (z x) (actualNativeOrthoSpinFirst h z x)) := by
  let F := actualSpinFrame (h x)
  let Z := diracJet (actualNativeOrthoSpinFirst h z x)
  let L := actualNativeRealSpinPairLeft (z x)
  funext i
  unfold actualNativeSpinB
  rw [actual_native_Dirac_reads_actual_orthonormal_first_jet h z x,
    actual_native_Clifford_basis_real_sum]
  change L (∑ a : Ix3,F i a • cl a Z)=∑ a : Ix3,F i a*L (cl a Z)
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]

theorem actual_native_frame_energy_current_read
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel)
    (sy : ∀ a b,h x a b=h x b a) (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    let dz := actualNativeOrthoSpinFirst h z x
    actualNativeSpinEnergyW h z x=(actualSpinFrame (h x)).mulVec
      (normJet (z x) dz+(2:ℝ) • diracCurrent (z x) dz) := by
  dsimp only
  rw [actualNativeSpinEnergyW,actual_native_frame_norm_gradient_read h z x sy po zd,
    actual_native_frame_Dirac_current_read h z x,Matrix.mulVec_add,Matrix.mulVec_smul]

#print axioms actual_native_ortho_norm_covector
#print axioms actual_native_frame_energy_current_read
#print axioms actual_native_frame_covector_dot_pull
end
end EMClassification.Tod3.SpinClifford
