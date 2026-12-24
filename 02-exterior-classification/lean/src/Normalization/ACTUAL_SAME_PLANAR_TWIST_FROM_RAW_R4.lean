import TOD2_NORM_ACTUAL_DETERMINISTIC_FRAME_FROM_PHASE_R2
import TOD2_NORM_ACTUAL_DKILLING_ADAPTED_FRAME_ROWS_R3
import TOD2_NORM_ACTUAL_SHIFT_TWIST_COEFFICIENT_MAP
import TOD2_NORM_ACTUAL_PLANAR_TWIST_ROWS_READ

/-! The actual normalized g and its original dT, on the
same lifted tangent, produce the entire planar twist formula.
The transverse frame is the deterministic one used to bound
the native coefficient C and the db-linear ell. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4900
set_option maxHeartbeats 5000000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

theorem norm_actual_stationary_covector_row_read
    (W:FourMatrix) (Y e₀ e₁:Fin 3→ℝ) :
    let J := normOriginalStationaryFrameColumns Y e₀ e₁
    let O := fun i:Ix3=>W 0 i.succ
    (Jᵀ*W*J) 0 1=O ⬝ᵥ Y ∧
      (Jᵀ*W*J) 0 2=O ⬝ᵥ e₀ ∧ (Jᵀ*W*J) 0 3=O ⬝ᵥ e₁ := by
  intro J O
  constructor
  · simp [J,O,normOriginalStationaryFrameColumns,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Fin.sum_univ_succ]
  constructor
  · simp [J,O,normOriginalStationaryFrameColumns,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Fin.sum_univ_succ]
  · simp [J,O,normOriginalStationaryFrameColumns,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Fin.sum_univ_succ]

theorem norm_actual_raw_horizontal_measure_read
    (b:Ix3→ℝ) (M:TransverseMatrix) (W:Ix3→ℝ) (v:Fin 2→ℝ) (i:Fin 2) :
    let A := fun j:Fin 2=>v j+b j.castSucc/b 2
    let Ω := fun j:Fin 2=>W j.castSucc+v j*W 2
    let e := normTransverseActualOrthoBasis b M
    (M *ᵥ (Ω-W 2 • A)) i=W ⬝ᵥ e i := by
  intro A Ω e
  fin_cases i <;>
    norm_num [A,Ω,e,normTransverseActualOrthoBasis,normTransverseActualHorizontal,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.smul_apply,smul_eq_mul]
  all_goals ring

theorem norm_actual_same_original_point_planar_twist
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (x:E)
    (ε:ℝ) (f0:0<f x) (e0:0≤ε) (e1:ε≤1/48)
    (hSym:(h x)ᵀ=h x) (B:1/2≤b x 2)
    (hh:∀i j:Ix3,|h x i j-(if i=j then 1 else 0)|≤ε)
    (hq:∀i:Fin 2,|b x i.castSucc/b x (2:Ix3)|≤ε) (v:Fin 2→ℝ) :
    let F := f x
    let g := normOriginalStationaryMetricBlock F (b x) (h x)
    let K := normActualNormalizedKillingTwoOnCut f b x
    let O := fun i:Ix3=>physicalPointDual g K 1 0 i.succ
    let A := fun i:Fin 2=>v i+b x i.castSucc/b x 2
    let Ω := fun i:Fin 2=>O i.castSucc+v i*O 2
    let G := D f (endUnitAxis 2) x
    let df := fun i:Fin 2=>D f (endUnitAxis i.castSucc) x+v i*G
    let C := normActualStationaryCAt F (b x) (h x)
    let ℓ := fun i:Fin 2=>∑j:Ix3,∑k:Ix3,
      normActualStationaryEllCoeffAt F (b x) (h x) i j k*normStationaryActualShiftCurl b x j k
    Ω=O 2 • A+C *ᵥ (df-G • A)+F • ℓ := by
  intro F g K O A Ω G df C ℓ
  let β := normActualFixedSpatialShiftLength (h x) (b x)
  let N := normActualFixedSpatialLapse F (h x) (b x)
  let Y := normActualFixedSpatialUnitShift (h x) (b x)
  let r := normActualStationaryGramCoordinates (h x) (b x)
  let M := normGramPositiveInverseRootAt r
  let V := normGramPositiveRootAt r
  let e := normTransverseActualOrthoBasis (b x) M
  let J := normOriginalStationaryFrameColumns Y (e 0) (e 1)
  let u := fun i:Ix3=>D f (endUnitAxis i) x
  let db := fun i j:Ix3=>normStationaryActualShiftCurl b x i j
  obtain ⟨_,_,_,_,_,N0,N2,_,j0,hg,_,iv,_,_,_,_⟩ :=
    norm_actual_fixed_stationary_frame_from_same_phase F ε (b x) (h x) f0 e0 e1 hSym B hh hq
  have gd : g.det<0 := by
    have eq := congrArg Matrix.det (show normTwistGram F β=Jᵀ*g*J from hg)
    rw [norm_twist_actual_frame_determinant,←N2,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at eq
    have h : g.det*(J.det)^2= -(N^2) := calc
      _=J.det*g.det*J.det := by ring
      _=_ := eq.symm
    by_contra! H
    have j := mul_nonneg H (sq_nonneg J.det)
    linarith only [j,h,sq_pos_of_pos N0]
  have j : 0<J.det := j0
  have ori : (1:ℝ)*J.det>0 := by rw [one_mul];exact j
  have dK := norm_actual_Killing_twoform_adapted_native_rows f b x Y (e 0) (e 1)
  have row := norm_actual_twist_same_Hodge_geometric_transport g K J 1 (Or.inl rfl) gd
    N F β (u ⬝ᵥ Y) (u ⬝ᵥ e 0) (u ⬝ᵥ e 1) (normOriginalSpatialPair db (e 0) (e 1))
    (normOriginalSpatialPair db Y (e 0)) (normOriginalSpatialPair db Y (e 1)) N0 N2 hg dK ori
  have slots := norm_actual_stationary_covector_row_read (physicalPointDual g K 1) Y (e 0) (e 1)
  have S₀ : (Jᵀ*physicalPointDual g K 1*J) 0 2=O ⬝ᵥ e 0 := slots.2.1
  have S₁ : (Jᵀ*physicalPointDual g K 1*J) 0 3=O ⬝ᵥ e 1 := slots.2.2
  let B₀ := fun i=>normOriginalSpatialPair db Y (e i)
  have dφ (i:Fin 2) : (M *ᵥ (df-G • A)) i=u ⬝ᵥ e i :=
    norm_actual_raw_horizontal_measure_read (b x) M u v i
  have dΩ (i:Fin 2) : (M *ᵥ (Ω-O 2 • A)) i=O ⬝ᵥ e i :=
    norm_actual_raw_horizontal_measure_read (b x) M O v i
  have eq : M *ᵥ (Ω-O 2 • A)=N⁻¹ • (normPhysicalPlanarQuarterTurn *ᵥ
      (β • (M *ᵥ (df-G • A))+F • B₀)) := by
    funext i
    rw [dΩ i]
    let T := β • (M *ᵥ (df-G • A))+F • B₀
    have t₀ : (normPhysicalPlanarQuarterTurn *ᵥ T) 0= -T 1 := by
      simp [normPhysicalPlanarQuarterTurn,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    have t₁ : (normPhysicalPlanarQuarterTurn *ᵥ T) 1=T 0 := by
      simp [normPhysicalPlanarQuarterTurn,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    change O ⬝ᵥ e i=(N⁻¹ • (normPhysicalPlanarQuarterTurn *ᵥ T)) i
    fin_cases i
    · change O ⬝ᵥ e 0=N⁻¹*(normPhysicalPlanarQuarterTurn *ᵥ T) 0
      rw [t₀,←S₀]
      have e₀ := row.2.1
      rw [←dφ 1] at e₀
      exact e₀.trans (by unfold T B₀;simp [Pi.smul_apply,smul_eq_mul];ring)
    · change O ⬝ᵥ e 1=N⁻¹*(normPhysicalPlanarQuarterTurn *ᵥ T) 1
      rw [t₁,←S₁]
      have e₁ := row.2.2
      rw [←dφ 0] at e₁
      exact e₁
  have L : normActualPlanarTwistEll N V B₀=ℓ := by
    funext i
    exact norm_actual_stationary_ell_is_finite_physical_db F (b x) (h x) db i
  have S := norm_actual_planar_twist_rows_to_same_Omega N β F (O 2) G A df Ω B₀ M V iv eq
  rwa [L] at S

end
end EMClassification
#print axioms EMClassification.norm_actual_stationary_covector_row_read
#print axioms EMClassification.norm_actual_raw_horizontal_measure_read
#print axioms EMClassification.norm_actual_same_original_point_planar_twist
