import TOD2_NORM_ACTUAL_SAME_PLANAR_TWIST_FROM_RAW_R4

/-! The actual normal-plane rotation M only multiplies the
physical alternating form by det M. The original transverse
vertical component of the twist bounds the same db. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4820
set_option maxHeartbeats 4150000
local notation "E" => SpaceModel

theorem norm_actual_transverse_db_determinant
    (b:Ix3→ℝ) (M:TransverseMatrix) (K:Matrix Ix3 Ix3 ℝ)
    (alt:∀i j,K i j= -K j i) :
    let S := normTransverseActualHorizontal b
    let e := normTransverseActualOrthoBasis b M
    normOriginalSpatialPair K (e 0) (e 1)=
      (M 0 0*M 1 1-M 0 1*M 1 0)*normOriginalSpatialPair K (S 0) (S 1) := by
  intro S e
  have diag (i:Ix3) : K i i=0 := by linarith only [alt i i]
  have a := alt (1:Ix3) 0
  have c := alt (2:Ix3) 0
  have d := alt (2:Ix3) 1
  simp [e,S,normTransverseActualOrthoBasis,normOriginalSpatialPair,dotProduct,Matrix.mulVec,
    Fin.sum_univ_succ,diag,a,c,d]
  ring

theorem norm_actual_transverse_det_lower_bound
    (M:TransverseMatrix) (h:∀i j:Fin 2,|M i j-(1:TransverseMatrix) i j|≤1/4) :
    (1/2:ℝ)≤M 0 0*M 1 1-M 0 1*M 1 0 := by
  have a : 3/4≤M 0 0 := by have q := (abs_le.mp (h 0 0)).1;norm_num at q ⊢;linarith
  have d : 3/4≤M 1 1 := by have q := (abs_le.mp (h 1 1)).1;norm_num at q ⊢;linarith
  have c : |M 0 1|≤1/4 := by simpa using h 0 1
  have b : |M 1 0|≤1/4 := by simpa using h 1 0
  have m := mul_le_mul a d (by norm_num : (0:ℝ)≤3/4) (by linarith only [a])
  have n : M 0 1*M 1 0≤(1/4:ℝ)^2 := calc
    _≤|M 0 1*M 1 0| := le_abs_self _
    _≤(1/4:ℝ)*(1/4) := by rw [abs_mul];exact mul_le_mul c b (abs_nonneg _) (by norm_num)
    _=_ := by ring
  linarith only [m,n]

theorem norm_actual_transverse_same_db_Y_row
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (x:E)
    (ε:ℝ) (f0:0<f x) (e0:0≤ε) (e1:ε≤1/48)
    (hSym:(h x)ᵀ=h x) (B:1/2≤b x 2)
    (hh:∀i j:Ix3,|h x i j-(if i=j then 1 else 0)|≤ε)
    (hq:∀i:Fin 2,|b x i.castSucc/b x (2:Ix3)|≤ε) :
    let _β := normActualFixedSpatialShiftLength (h x) (b x)
    let N := normActualFixedSpatialLapse (f x) (h x) (b x)
    let Y := normActualFixedSpatialUnitShift (h x) (b x)
    let M := normGramPositiveInverseRootAt (normActualStationaryGramCoordinates (h x) (b x))
    let G := normOriginalStationaryMetricBlock (f x) (b x) (h x)
    let K := normActualNormalizedKillingTwoOnCut f b x
    let O := fun i:Ix3=>physicalPointDual G K 1 0 i.succ
    let db := fun i j:Ix3=>normStationaryActualShiftCurl b x i j
    let S := normTransverseActualHorizontal (b x)
    (O ⬝ᵥ Y)=N*(M 0 0*M 1 1-M 0 1*M 1 0)*normOriginalSpatialPair db (S 0) (S 1) := by
  intro β N Y M G K O db S
  let e := normTransverseActualOrthoBasis (b x) M
  let J := normOriginalStationaryFrameColumns Y (e 0) (e 1)
  let u := fun i:Ix3=>normActualOrdinaryPartial f (endUnitAxis i) x
  obtain ⟨_,_,_,_,_,N0,N2,_,j0,hg,_,_,_,_,_,_⟩ :=
    norm_actual_fixed_stationary_frame_from_same_phase (f x) ε (b x) (h x) f0 e0 e1 hSym B hh hq
  have gd : G.det<0 := by
    have Jdet := congrArg Matrix.det (show normTwistGram (f x) β=Jᵀ*G*J from hg)
    rw [norm_twist_actual_frame_determinant,←N2,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at Jdet
    have h : G.det*(J.det)^2= -(N^2) := calc
      _=J.det*G.det*J.det := by ring
      _=_ := Jdet.symm
    by_contra! H
    have j := mul_nonneg H (sq_nonneg J.det)
    linarith only [j,h,sq_pos_of_pos N0]
  have ori : 0<(1:ℝ)*J.det := by rw [one_mul];exact j0
  have dK := norm_actual_Killing_twoform_adapted_native_rows f b x Y (e 0) (e 1)
  have row := norm_actual_twist_same_Hodge_geometric_transport G K J 1 (Or.inl rfl) gd
    N (f x) β (u ⬝ᵥ Y) (u ⬝ᵥ e 0) (u ⬝ᵥ e 1) (normOriginalSpatialPair db (e 0) (e 1))
    (normOriginalSpatialPair db Y (e 0)) (normOriginalSpatialPair db Y (e 1)) N0 N2 hg dK ori
  have slots := norm_actual_stationary_covector_row_read (physicalPointDual G K 1) Y (e 0) (e 1)
  have alt (i j:Ix3) : db i j= -db j i := by unfold db normStationaryActualShiftCurl;ring
  have e₀ := norm_actual_transverse_db_determinant (b x) M db alt
  rw [←slots.1,row.1,e₀]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_transverse_db_determinant
#print axioms EMClassification.norm_actual_transverse_det_lower_bound
#print axioms EMClassification.norm_actual_transverse_same_db_Y_row
