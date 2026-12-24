import NULL_AREA_CHART_GRADIENT_JET_R3

/-! Geometric form of the actual graph symbol in the graph-adapted
stationary chart (τ-u,x). Its bracket is exactly the inverse
of the induced spatial metric, and dividing its current-density
coefficient by the induced physical volume gives L² h⁻¹. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped BigOperators
noncomputable section

def actualFillingAdaptedSpatialMetric (G : Matrix Ix4 Ix4 ℝ) : Matrix Ix3 Ix3 ℝ :=
  G.submatrix Fin.succ Fin.succ

def actualFillingAdaptedSpatialBracket (G : Matrix Ix4 Ix4 ℝ) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>G⁻¹ i.succ j.succ-G⁻¹ i.succ 0*G⁻¹ 0 j.succ/G⁻¹ 0 0

theorem actualFilling_adapted_spatial_det_same_pressure
    (G : Matrix Ix4 Ix4 ℝ) (d : IsUnit G.det) :
    (actualFillingAdaptedSpatialMetric G).det=G⁻¹ 0 0*G.det := by
  have nz : G.det≠0 := d.ne_zero
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero,zero_add,pow_zero,one_mul,Fin.succAbove_zero,
    actualFillingAdaptedSpatialMetric]
  field_simp [nz]

theorem actualFilling_adapted_spatial_symbol_is_induced_inverse
    (G : Matrix Ix4 Ix4 ℝ) (d : IsUnit G.det) (T : G⁻¹ 0 0≠0) :
    actualFillingAdaptedSpatialBracket G=(actualFillingAdaptedSpatialMetric G)⁻¹ := by
  let h := actualFillingAdaptedSpatialMetric G
  let q := G⁻¹
  let B := actualFillingAdaptedSpatialBracket G
  have hu : IsUnit h.det := by
    apply isUnit_iff_ne_zero.mpr
    change (actualFillingAdaptedSpatialMetric G).det≠0
    rw [actualFilling_adapted_spatial_det_same_pressure G d]
    exact mul_ne_zero T d.ne_zero
  have M : G*q=1 := Matrix.mul_nonsing_inv G d
  have E (i j : Ix3) :
      (∑ k : Ix3,h i k*q k.succ j.succ)=(1:Matrix Ix3 Ix3 ℝ) i j-G i.succ 0*q 0 j.succ := by
    have p := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A i.succ j.succ) M
    rw [Matrix.mul_apply,Fin.sum_univ_succ] at p
    have v : (1:Matrix Ix4 Ix4 ℝ) i.succ j.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
      simp [Matrix.one_apply]
    rw [v] at p
    change G i.succ 0*q 0 j.succ+(∑ k : Ix3,h i k*q k.succ j.succ)=(1:Matrix Ix3 Ix3 ℝ) i j at p
    linarith only [p]
  have C (i : Ix3) : (∑ k : Ix3,h i k*q k.succ 0)= -(G i.succ 0*q 0 0) := by
    have p := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A i.succ 0) M
    rw [Matrix.mul_apply,Fin.sum_univ_succ] at p
    have v : (1:Matrix Ix4 Ix4 ℝ) i.succ 0=0 := by simp [Fin.succ_ne_zero]
    rw [v] at p
    change G i.succ 0*q 0 0+(∑ k : Ix3,h i k*q k.succ 0)=0 at p
    linarith only [p]
  have W : h*B=1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : Ix3,h i k*(q k.succ j.succ-q k.succ 0*q 0 j.succ/q 0 0))=_
    simp only [mul_sub,Finset.sum_sub_distrib]
    have R :
        (∑ k : Ix3,h i k*(q k.succ 0*q 0 j.succ/q 0 0))=
          (∑ k : Ix3,h i k*q k.succ 0)*(q 0 j.succ/q 0 0) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _=>by ring)
    rw [E i j,R,C i]
    have q0 : q 0 0≠0 := T
    field_simp [q0]
    ring
  change B=h⁻¹
  calc
    B = h⁻¹*(h*B) := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul]
    _ = h⁻¹ := by rw [W,mul_one]

theorem actualFilling_symbol_density_divided_by_induced_density
    (G : Matrix Ix4 Ix4 ℝ) (d : G.det<0) (p : 0< -(G⁻¹ 0 0))
    (i j : Ix3) :
    let P := -(G⁻¹ 0 0)
    let H := actualFillingAdaptedSpatialMetric G
    (Real.sqrt (-G.det)/Real.sqrt P*actualFillingAdaptedSpatialBracket G i j)/Real.sqrt H.det =
      P⁻¹*H⁻¹ i j := by
  intro P H
  have nz : G.det≠0 := ne_of_lt d
  have T : G⁻¹ 0 0≠0 := by intro h; rw [h,neg_zero] at p; exact (lt_irrefl _ p)
  have ex : H.det=(-G.det)*P := by
    rw [actualFilling_adapted_spatial_det_same_pressure G (isUnit_iff_ne_zero.mpr nz)]
    dsimp only [P]
    ring
  rw [actualFilling_adapted_spatial_symbol_is_induced_inverse G (isUnit_iff_ne_zero.mpr nz) T,ex,
    Real.sqrt_mul (neg_nonneg.mpr d.le)]
  have sq : (Real.sqrt P)^2=P := Real.sq_sqrt p.le
  have sp : Real.sqrt P≠0 := (Real.sqrt_pos.mpr p).ne'
  have sg : Real.sqrt (-G.det)≠0 := (Real.sqrt_pos.mpr (neg_pos.mpr d)).ne'
  change ((Real.sqrt (-G.det)/Real.sqrt P*H⁻¹ i j)/(Real.sqrt (-G.det)*Real.sqrt P))=P⁻¹*H⁻¹ i j
  calc
    _ = ((Real.sqrt P)^2)⁻¹*H⁻¹ i j := by field_simp [sp,sg]
    _ = _ := by rw [sq]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_adapted_spatial_det_same_pressure
#print axioms EMClassification.Tod4.actualFilling_adapted_spatial_symbol_is_induced_inverse
#print axioms EMClassification.Tod4.actualFilling_symbol_density_divided_by_induced_density
