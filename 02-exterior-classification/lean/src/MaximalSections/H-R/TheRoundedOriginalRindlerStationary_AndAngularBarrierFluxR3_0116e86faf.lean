import TOD4_TOD5_GRAPH_ACTUAL_THE_COROTATING_DEGENERATE_MODEL_HAS_TIME_INDEPENDENT_DENSITY_AND_UNSHIFTED_INVERSE_CLOCK_R2
import TOD4_GRAPH_MEAN_CURVATURE_R8
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function Matrix
open scoped BigOperators Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The original nondegenerate stationary angular shear leaves the genuine
signed radial differential unchanged; the coefficient x is κ times the
smooth, strictly positive rounded physical radius. -/
def c30rTod5RindlerStationaryShear (Y : Fin 2→ℝ) : Matrix Ix4 Ix4 ℝ :=
  !![1,0,0,0;0,1,0,0;Y 0,0,1,0;Y 1,0,0,1]

def c30rTod5RindlerStationaryDiagonal (Γ x : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix Ix4 Ix4 ℝ :=
  !![-(Γ*x^2),0,0,0;0,Γ,0,0;0,0,γ 0 0,γ 0 1;0,0,γ 1 0,γ 1 1]

def c30rTod5RindlerStationaryPhysicalMatrix
    (Γ x : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2→ℝ) : Matrix Ix4 Ix4 ℝ :=
  let A := c30rTod5RindlerStationaryShear Y
  A.transpose * c30rTod5RindlerStationaryDiagonal Γ x γ * A

private theorem c30rTod5RindlerStationaryShearDet (Y : Fin 2→ℝ) :
    (c30rTod5RindlerStationaryShear Y).det=1 := by
  let J := c30rTod5RindlerStationaryShear Y
  have D : J.submatrix Fin.succ Fin.succ=(1:Matrix Ix3 Ix3 ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,c30rTod5RindlerStationaryShear,Matrix.one_apply]
  have U0 : J 0 0=1 := rfl
  have U1 (j : Ix3) : J 0 j.succ=0 := by fin_cases j <;> rfl
  change J.det=1
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [U0,U1,D]

/-- Determinant and the two inverse columns are computed from the very
same native physical matrix; no independent lapse, pressure, inverse or
density is put on a collar. The angular entries of the time column keep
both true angular velocities. -/
theorem c30rTod5_the_same_rindler_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns
    (Γ x : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2→ℝ)
    (Γ₀ : 0<Γ) (x₀ : 0<x) (γ₀ : 0<γ.det) :
    let M := c30rTod5RindlerStationaryPhysicalMatrix Γ x γ Y
    M.det= -(Γ*x)^2*γ.det ∧ Real.sqrt (-M.det)=Γ*x*Real.sqrt γ.det ∧
    (∀ i,(M⁻¹) i 0=(![(-1)/(Γ*x^2),0,(Y 0)/(Γ*x^2),(Y 1)/(Γ*x^2)] : Ix4→ℝ) i) ∧
    (∀ i,(M⁻¹) i 1=(![0,Γ⁻¹,0,0] : Ix4→ℝ) i) := by
  intro M
  let J := c30rTod5RindlerStationaryShear Y
  let D := c30rTod5RindlerStationaryDiagonal Γ x γ
  have JU : J.det=1 := c30rTod5RindlerStationaryShearDet Y
  have d0 : D.det= -(Γ*x)^2*γ.det := by
    have Dread : D=actualGraphOneAxisBlock (-(Γ*x^2)) (actualGraphOneAxisBlock (Γ) γ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [Dread,actualGraph_one_axis_block_exact_determinant,actualGraph_one_axis_block_exact_determinant]
    ring
  have dm : M.det= -(Γ*x)^2*γ.det := by
    change (J.transpose*D*J).det=_
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,JU,d0,one_mul,mul_one]
  have neg : M.det<0 := by rw [dm]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (mul_pos Γ₀ x₀))) γ₀
  have inv : M⁻¹*M=1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr neg.ne)
  let b₀ : Ix4→ℝ := ![(-1)/(Γ*x^2),0,(Y 0)/(Γ*x^2),(Y 1)/(Γ*x^2)]
  let b₁ : Ix4→ℝ := ![0,Γ⁻¹,0,0]
  let j₀ : Ix4→ℝ := ![(-1)/(Γ*x^2),0,0,0]
  let j₁ : Ix4→ℝ := ![0,Γ⁻¹,0,0]
  let v₀ : Ix4→ℝ := ![1,0,0,0]
  let v₁ : Ix4→ℝ := ![0,1,0,0]
  have jb₀ : J *ᵥ b₀=j₀ := by
    funext i
    fin_cases i <;>
      simp [J,c30rTod5RindlerStationaryShear,b₀,j₀,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring
  have jb₁ : J *ᵥ b₁=j₁ := by
    funext i
    fin_cases i <;> simp [J,c30rTod5RindlerStationaryShear,b₁,j₁,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  have Dj₀ : D *ᵥ j₀=v₀ := by
    funext i
    fin_cases i <;>
      simp [D,c30rTod5RindlerStationaryDiagonal,actualGraphOneAxisBlock,j₀,v₀,Matrix.mulVec,
        dotProduct,Fin.sum_univ_four,Γ₀.ne',x₀.ne'] <;> field_simp [Γ₀.ne',x₀.ne']
  have Dj₁ : D *ᵥ j₁=v₁ := by
    funext i
    fin_cases i <;>
      simp [D,c30rTod5RindlerStationaryDiagonal,actualGraphOneAxisBlock,j₁,v₁,Matrix.mulVec,
        dotProduct,Fin.sum_univ_four,Γ₀.ne',x₀.ne'] <;> field_simp [Γ₀.ne',x₀.ne']
  have t₀ : J.transpose *ᵥ v₀=v₀ := by
    funext i
    fin_cases i <;> simp [J,c30rTod5RindlerStationaryShear,v₀,Matrix.transpose_apply,
      Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  have t₁ : J.transpose *ᵥ v₁=v₁ := by
    funext i
    fin_cases i <;> simp [J,c30rTod5RindlerStationaryShear,v₁,Matrix.transpose_apply,
      Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  have Mb₀ : M *ᵥ b₀=v₀ := by
    change ((J.transpose*D)*J)*ᵥb₀=_
    rw [←Matrix.mulVec_mulVec,jb₀,←Matrix.mulVec_mulVec,Dj₀,t₀]
  have Mb₁ : M *ᵥ b₁=v₁ := by
    change ((J.transpose*D)*J)*ᵥb₁=_
    rw [←Matrix.mulVec_mulVec,jb₁,←Matrix.mulVec_mulVec,Dj₁,t₁]
  have c₀ : M⁻¹ *ᵥ v₀=b₀ := by rw [←Mb₀,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  have c₁ : M⁻¹ *ᵥ v₁=b₁ := by rw [←Mb₁,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  refine ⟨dm,?_,?_,?_⟩
  · rw [dm,neg_mul,neg_neg,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_pos Γ₀ x₀).le]
  · intro i
    have h := congrFun c₀ i
    simpa [v₀,b₀,Matrix.mulVec,dotProduct,Fin.sum_univ_four] using h
  · intro i
    have h := congrFun c₁ i
    simpa [v₁,b₁,Matrix.mulVec,dotProduct,Fin.sum_univ_four] using h


/-- Read the true level-set pressure, ambient volume density and exact
radial/angular graph currents of the rounded nondegenerate physical
end. Here x=κρ with the native signed radial differential unchanged. -/
theorem c30rTod5_the_original_rindler_stationary_metric_reads_the_actual_weighted_radial_and_angular_barrier_current
    (G : Cov2) (p : GraphSlopeField) (z : SpaceTimeModel)
    (Γ x b : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2→ℝ)
    (Γ₀ : 0<Γ) (x₀ : 0<x) (γ₀ : 0<γ.det)
    (M : G z=c30rTod5RindlerStationaryPhysicalMatrix Γ x γ Y)
    (slope : ∀ i,p z i=if i=0 then b else 0)
    (P : 0<1-x^2*b^2) :
    let d := Real.sqrt γ.det
    let K := d*Real.sqrt Γ/Real.sqrt (1-x^2*b^2)
    stationaryGraphPressure G p z=(1-x^2*b^2)/(Γ*x^2) ∧
    chartVolumeDensity G z=Γ*x*d ∧
    stationaryGraphSpatialFlux G p z 0=K*x^2*b ∧
    ∀ i : Fin 2,stationaryGraphSpatialFlux G p z i.succ= -K*Y i := by
  intro d K
  obtain ⟨det0,vol,inv0,inv1⟩ :=
    c30rTod5_the_same_rindler_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns
      Γ x γ Y Γ₀ x₀ γ₀
  rw [←M] at det0 vol inv0 inv1
  have U : (G z).det<0 := by
    rw [det0]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (mul_pos Γ₀ x₀))) γ₀
  have vv : chartVolumeDensity G z=Γ*x*d := by
    unfold chartVolumeDensity
    rw [abs_of_neg U,vol]
  have q00 : ((G z)⁻¹) 0 0=(-1)/(Γ*x^2) := inv0 0
  have q01 : ((G z)⁻¹) 0 1=0 := inv1 0
  have q10 : ((G z)⁻¹) 1 0=0 := inv0 1
  have q11 : ((G z)⁻¹) 1 1=Γ⁻¹ := inv1 1
  have row (i : Ix4) : (∑ j:Ix3,((G z)⁻¹) i j.succ*p z j)=((G z)⁻¹) i 1*b := by
    simp [Fin.sum_univ_three,slope]
  have ps : stationaryGraphPressure G p z=(1-x^2*b^2)/(Γ*x^2) := by
    change 0-((G z)⁻¹) 0 0+2*(∑ i:Ix3,((G z)⁻¹) 0 i.succ*p z i)-
      (∑ i:Ix3,∑ j:Ix3,((G z)⁻¹) i.succ j.succ*p z i*p z j)=_
    have L : (∑ i:Ix3,∑ j:Ix3,((G z)⁻¹) i.succ j.succ*p z i*p z j)=((G z)⁻¹) 1 1*b^2 := by
      simp [Fin.sum_univ_three,slope,pow_two,mul_assoc]
    rw [row,L,q00,q01,q11]
    field_simp [Γ₀.ne',x₀.ne']
    ring
  let a := Real.sqrt Γ
  let r := Real.sqrt (1-x^2*b^2)
  have ap : 0<a := Real.sqrt_pos.2 Γ₀
  have rp : 0<r := Real.sqrt_pos.2 P
  have press : Real.sqrt (stationaryGraphPressure G p z)=r/(a*x) := by
    rw [ps,Real.sqrt_div P.le,Real.sqrt_mul Γ₀.le,Real.sqrt_sq x₀.le]
  have fld (i : Ix3) : stationaryGraphSpatialFlux G p z i=
      Γ*x*d*(((G z)⁻¹) i.succ 1*b-((G z)⁻¹) i.succ 0)/(r/(a*x)) := by
    rw [stationaryGraphFlux_original_formula G p z i U,vol,row,press]
  refine ⟨ps,vv,?_ ,?_⟩
  · rw [fld]
    change Γ*x*d*(((G z)⁻¹) 1 1*b-((G z)⁻¹) 1 0)/(r/(a*x))=_
    rw [q11,q10]
    change Γ*x*d*(Γ⁻¹*b-0)/(r/(a*x))=(d*a/r)*x^2*b
    field_simp [Γ₀.ne',x₀.ne',ap.ne',rp.ne']
    ring
  · intro i
    have r1 : ((G z)⁻¹) i.succ.succ 1=0 := by
      fin_cases i
      · exact inv1 2
      · exact inv1 3
    have r0 : ((G z)⁻¹) i.succ.succ 0=Y i/(Γ*x^2) := by
      fin_cases i
      · exact inv0 2
      · exact inv0 3
    rw [fld,r1,r0]
    change Γ*x*d*(0*b-Y i/(Γ*x^2))/(r/(a*x))= -(d*a/r)*Y i
    field_simp [Γ₀.ne',x₀.ne',ap.ne',rp.ne']
    ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_rindler_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns
#print axioms EMClassification.Tod4.c30rTod5_the_original_rindler_stationary_metric_reads_the_actual_weighted_radial_and_angular_barrier_current
