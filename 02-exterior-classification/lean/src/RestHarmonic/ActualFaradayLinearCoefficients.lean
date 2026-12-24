import integration_tod3.RestActualMaxwellExplicitPotentialRecovery
import integration_tod3.RestActualSignedMaxwellPair

/-! For fixed original g and the fixed orientation, the actual
reconstructed Faraday tensor is genuinely linear in the pair
of potential differentials. The metric-dependent factors
remain outside this first-jet linear map. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

abbrev RestMaxwellGradientPair := (Ix3→ℝ)×(Ix3→ℝ)

theorem rest_actual_orthoEM2_add (e e' m m' : Ix3→ℝ) :
    orthoEM2 (e+e') (m+m')=orthoEM2 e m+orthoEM2 e' m' := by
  ext i j
  rw [Matrix.add_apply]
  fin_cases i <;> fin_cases j <;> simp [orthoEM2,Pi.add_apply,add_comm]

theorem rest_actual_orthoEM2_smul (e m : Ix3→ℝ) (t : ℝ) :
    orthoEM2 (t • e) (t • m)=t • orthoEM2 e m := by
  change orthoEM2 (fun i=>t*e i) (fun i=>t*m i)=t • orthoEM2 e m
  exact (orthoEM2_times t e m).symm

theorem rest_actual_spatial_block_add (A B : Matrix Ix4 Ix4 ℝ) :
    restSpatialBlock (A+B)=restSpatialBlock A+restSpatialBlock B := rfl

theorem rest_actual_spatial_block_sub (A B : Matrix Ix4 Ix4 ℝ) :
    restSpatialBlock (A-B)=restSpatialBlock A-restSpatialBlock B := rfl

theorem rest_actual_spatial_block_smul (A : Matrix Ix4 Ix4 ℝ) (t : ℝ) :
    restSpatialBlock (t • A)=t • restSpatialBlock A := rfl

theorem rest_actual_recovered_spatial_add
    (G : Matrix Ix4 Ix4 ℝ) (s : ℝ) (e e' m m' : Ix3→ℝ) :
    restPhysicalRecoveredSpatial G s (e+e') (m+m')=
      restPhysicalRecoveredSpatial G s e m+restPhysicalRecoveredSpatial G s e' m' := by
  let z := s/(Real.sqrt (-G.det))
  have hm : (fun j : Ix3=>z*(m+m') j)=(fun j : Ix3=>z*m j)+(fun j : Ix3=>z*m' j) := by
    funext i
    simp only [Pi.add_apply,mul_add]
  have E : orthoEM2 (e+e') 0=orthoEM2 e 0+orthoEM2 e' 0 := by
    simpa only [zero_add] using rest_actual_orthoEM2_add e e' 0 0
  have M : orthoEM2 0 (fun j=>z*(m+m') j)=
      orthoEM2 0 (fun j=>z*m j)+orthoEM2 0 (fun j=>z*m' j) := by
    rw [hm]
    simpa only [zero_add] using rest_actual_orthoEM2_add 0 0 (fun j=>z*m j) (fun j=>z*m' j)
  unfold restPhysicalRecoveredSpatial
  change restStationarySchur G*(restSpatialBlock (orthoEM2 0 (fun j=>z*(m+m') j))-
      restSpatialBlock (G⁻¹*orthoEM2 (e+e') 0*(G⁻¹).transpose))*(restStationarySchur G).transpose=_
  rw [M,E,mul_add,add_mul,rest_actual_spatial_block_add,rest_actual_spatial_block_add]
  rw [show ∀ a b c d : Matrix Ix3 Ix3 ℝ,a+b-(c+d)=a-c+(b-d) by intros; abel,
    mul_add,add_mul]

theorem rest_actual_recovered_spatial_smul
    (G : Matrix Ix4 Ix4 ℝ) (s : ℝ) (e m : Ix3→ℝ) (t : ℝ) :
    restPhysicalRecoveredSpatial G s (t • e) (t • m)=t • restPhysicalRecoveredSpatial G s e m := by
  let z := s/(Real.sqrt (-G.det))
  have hm : (fun j : Ix3=>z*(t • m) j)=t • (fun j : Ix3=>z*m j) := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have E : orthoEM2 (t • e) 0=t • orthoEM2 e 0 := by
    simpa only [smul_zero] using rest_actual_orthoEM2_smul e 0 t
  have M : orthoEM2 0 (fun j=>z*(t • m) j)=t • orthoEM2 0 (fun j=>z*m j) := by
    rw [hm]
    simpa only [smul_zero] using rest_actual_orthoEM2_smul 0 (fun j=>z*m j) t
  unfold restPhysicalRecoveredSpatial
  change restStationarySchur G*(restSpatialBlock (orthoEM2 0 (fun j=>z*(t • m) j))-
    restSpatialBlock (G⁻¹*orthoEM2 (t • e) 0*(G⁻¹).transpose))*(restStationarySchur G).transpose=_
  rw [M,E,Matrix.mul_smul,Matrix.smul_mul,rest_actual_spatial_block_smul,rest_actual_spatial_block_smul,
    ←smul_sub,Matrix.mul_smul,Matrix.smul_mul]

def restActualRecoveredMagneticRows (A : Matrix Ix3 Ix3 ℝ) : Ix3→ℝ :=
  ![A 1 2,A 2 0,A 0 1]

theorem rest_actual_recovered_magnetic_rows_add (A B : Matrix Ix3 Ix3 ℝ) :
    restActualRecoveredMagneticRows (A+B)=restActualRecoveredMagneticRows A+restActualRecoveredMagneticRows B := by
  funext i
  fin_cases i <;> norm_num [restActualRecoveredMagneticRows,Pi.add_apply,add_apply]

theorem rest_actual_recovered_magnetic_rows_smul (A : Matrix Ix3 Ix3 ℝ) (t : ℝ) :
    restActualRecoveredMagneticRows (t • A)=t • restActualRecoveredMagneticRows A := by
  funext i
  fin_cases i <;> norm_num [restActualRecoveredMagneticRows,Pi.smul_apply,Matrix.smul_apply]

def restPhysicalRecoveredFaradayLinear (G : Matrix Ix4 Ix4 ℝ) (s : ℝ) :
    RestMaxwellGradientPair→ₗ[ℝ] Matrix Ix4 Ix4 ℝ where
  toFun p := restPhysicalRecoveredFaraday G s p.1 p.2
  map_add' p q := by
    change orthoEM2 (p.1+q.1)
      (restActualRecoveredMagneticRows (restPhysicalRecoveredSpatial G s (p.1+q.1) (p.2+q.2)))=
      orthoEM2 p.1 (restActualRecoveredMagneticRows (restPhysicalRecoveredSpatial G s p.1 p.2))+
        orthoEM2 q.1 (restActualRecoveredMagneticRows (restPhysicalRecoveredSpatial G s q.1 q.2))
    rw [rest_actual_recovered_spatial_add,rest_actual_recovered_magnetic_rows_add,rest_actual_orthoEM2_add]
  map_smul' t p := by
    change orthoEM2 (t • p.1)
      (restActualRecoveredMagneticRows (restPhysicalRecoveredSpatial G s (t • p.1) (t • p.2)))=
      t • orthoEM2 p.1 (restActualRecoveredMagneticRows (restPhysicalRecoveredSpatial G s p.1 p.2))
    rw [rest_actual_recovered_spatial_smul,rest_actual_recovered_magnetic_rows_smul,rest_actual_orthoEM2_smul]

theorem rest_actual_Faraday_is_same_linear_jet
    (g F : Cov2) (x : SpaceTimeModel) (s : ℝ) (e m : Ix3→ℝ)
    (hs : s=1 ∨ s= -1) (hd : (g x).det<0) (hT : g x 0 0<0)
    (hg : (g x).transpose=g x)
    (hF : ∀ i j,F x i j= -F x j i)
    (hE : ∀ i : Ix3,e i=F x 0 i.succ)
    (hM : ∀ i : Ix3,m i=s*hodgeTwo g F x 0 i.succ) :
    F x=restPhysicalRecoveredFaradayLinear (g x) s (e,m) :=
  rest_true_Faraday_exact_from_same_two_timelike_gradients g F x s e m hs hd hT hg hF hE hM

#print axioms restPhysicalRecoveredFaradayLinear
#print axioms rest_actual_Faraday_is_same_linear_jet
end
end EMClassification.Tod3.RestHarmonic
