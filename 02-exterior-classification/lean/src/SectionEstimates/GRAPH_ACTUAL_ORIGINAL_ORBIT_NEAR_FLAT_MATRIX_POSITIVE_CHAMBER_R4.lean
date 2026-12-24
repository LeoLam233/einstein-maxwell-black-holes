import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_SMALL_ANNULAR_DATA_COMPACT_CHAMBER_R4

open Set Filter Function Metric Matrix
open scoped Topology Matrix ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Against the exact flat inverse, entrywise error at most 1/6
keeps half of the true Euclidean quadratic form. There is no
separate positive-definiteness input at the sample point. -/
theorem actualOuter_near_identity_inverse_has_uniform_positive_quadratic_form
    (B : Matrix Ix3 Ix3 ℝ)
    (h : ∀ i j,|B i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤(1/6:ℝ)) :
    ∀ v : Ix3→ℝ,(1/2:ℝ)*∑ i : Ix3,(v i)^2≤v ⬝ᵥ (B *ᵥ v) := by
  intro v
  let E := B-1
  let q := ∑ i : Ix3,(v i)^2
  have d (i j : Ix3) : |v i*(E i j*v j)|≤((v i)^2+(v j)^2)/12 := by
    rw [abs_mul,abs_mul]
    have D : |E i j|≤(1/6:ℝ) := h i j
    have ab : |v i| * |v j|≤((v i)^2+(v j)^2)/2 := by
      have T := sq_nonneg (|v i| - |v j|)
      rw [sub_sq,sq_abs,sq_abs] at T
      linarith only [T]
    calc
      _ ≤ |v i| * ((1/6:ℝ) * |v j|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right D (abs_nonneg _)) (abs_nonneg _)
      _ = (1/6:ℝ)*(|v i| * |v j|) := by ring
      _ ≤ (1/6:ℝ)*(((v i)^2+(v j)^2)/2) :=
        mul_le_mul_of_nonneg_left ab (by norm_num)
      _ = _ := by ring
  have V : |v ⬝ᵥ (E *ᵥ v)|≤q/2 := by
    change |∑ i : Ix3,v i*(∑ j : Ix3,E i j*v j)|≤q/2
    simp_rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i : Ix3,∑ j : Ix3,((v i)^2+(v j)^2)/12 := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>d i j))
      _ = _ := by
        unfold q
        simp only [Fin.sum_univ_three]
        ring
  have R : v ⬝ᵥ (E *ᵥ v)=v ⬝ᵥ (B *ᵥ v)-q := by
    unfold E
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
    congr 1
    unfold dotProduct q
    simp only [pow_two]
  have V' := (abs_le.mp V).1
  rw [R] at V'
  change (1/2:ℝ)*q≤v ⬝ᵥ (B *ᵥ v)
  linarith only [V']

abbrev ActualOuterOrbitMatrixSlots := Ix3→Ix3→ℝ

/-- A single fixed neighborhood of the exact flat physical matrix
controls the determinant, inverse rows, and quadratic form of the
same orbit metric. Its functions remain smooth on that room. -/
theorem actualOuter_actual_orbit_matrix_has_fixed_flat_positive_open_room :
    let e : ActualOuterOrbitMatrixSlots := fun i j=>(1:Matrix Ix3 Ix3 ℝ) i j
    ∃ δ>0,∀ A : ActualOuterOrbitMatrixSlots,dist A e≤δ→
      let γ := Matrix.of A
      (1/2:ℝ)≤γ.det ∧ γ.det≤2 ∧
      (∀ i j,|γ⁻¹ i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤(1/6:ℝ)) ∧
      (∀ v : Ix3→ℝ,(1/2:ℝ)*∑ i : Ix3,(v i)^2≤v ⬝ᵥ (γ⁻¹ *ᵥ v)) := by
  intro e
  let Γ : ActualOuterOrbitMatrixSlots→Matrix Ix3 Ix3 ℝ := Matrix.of
  let d : ActualOuterOrbitMatrixSlots→ℝ := fun A=>(Γ A).det
  have G (i j : Ix3) : ContDiff ℝ ∞ (fun A : ActualOuterOrbitMatrixSlots=>Γ A i j) := by
    change ContDiff ℝ ∞ (fun A : ActualOuterOrbitMatrixSlots=>A i j)
    let P : ActualOuterOrbitMatrixSlots→L[ℝ](Ix3→ℝ) := ContinuousLinearMap.proj i
    let Q : (Ix3→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
    exact (Q.comp P).contDiff
  have one : Γ e=1 := Matrix.ext (fun _ _=>rfl)
  have de : d e=1 := by unfold d; rw [one,Matrix.det_one]
  have DS : ContDiff ℝ ∞ d := contDiffOn_univ.mp
    (actualMatrix_det_contDiffOn univ Γ (fun i j=>(G i j).contDiffOn))
  let O := {A : ActualOuterOrbitMatrixSlots | 0<d A}
  have Oo : IsOpen O := isOpen_lt continuous_const DS.continuous
  have eO : e∈O := by change 0<d e; rw [de]; exact zero_lt_one
  have evD : ∀ᶠ A in 𝓝 e,d A∈Ioo (1/2:ℝ) 2 := by
    apply DS.continuous.continuousAt.tendsto.eventually
    apply isOpen_Ioo.mem_nhds
    rw [de]
    norm_num
  have evI (i j : Ix3) : ∀ᶠ A in 𝓝 e,|((Γ A)⁻¹) i j-(1:Matrix Ix3 Ix3 ℝ) i j|< (1/6:ℝ) := by
    let u : ActualOuterOrbitMatrixSlots→ℝ := fun A=>((Γ A)⁻¹) i j
    have S : ContDiffOn ℝ ∞ u O := actualMatrix_inverse_coefficient_contDiffOn O Γ
      (fun i j=>(G i j).contDiffOn) (fun _ X=>(show 0<d _ from X).ne') i j
    have C := S.continuousOn.continuousAt (Oo.mem_nhds eO)
    have ue : u e=(1:Matrix Ix3 Ix3 ℝ) i j := by simp [u,one,Matrix.inv_def]
    have E := C.tendsto.eventually (ball_mem_nhds (u e) (by norm_num : (0:ℝ)<1/6))
    filter_upwards [E] with A Y
    change |u A-(1:Matrix Ix3 Ix3 ℝ) i j|< (1/6:ℝ)
    rw [←ue,←Real.dist_eq]
    exact Y
  have E : ∀ᶠ A in 𝓝 e,∀ i j,|((Γ A)⁻¹) i j-(1:Matrix Ix3 Ix3 ℝ) i j|< (1/6:ℝ) :=
    Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (evI i))
  obtain ⟨r,r0,F⟩ := Metric.eventually_nhds_iff.mp (evD.and E)
  refine ⟨r/2,by positivity,fun A X=>?_⟩
  have rr : r/2<r := by linarith only [r0]
  have ⟨D,I⟩ := F (X.trans_lt rr)
  exact ⟨D.1.le,D.2.le,fun i j=>(I i j).le,
    actualOuter_near_identity_inverse_has_uniform_positive_quadratic_form ((Γ A)⁻¹) (fun i j=>(I i j).le)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_near_identity_inverse_has_uniform_positive_quadratic_form
#print axioms EMClassification.Tod4.actualOuter_actual_orbit_matrix_has_fixed_flat_positive_open_room
