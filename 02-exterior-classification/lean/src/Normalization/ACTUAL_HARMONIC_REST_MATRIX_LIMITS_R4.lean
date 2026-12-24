import TOD2_NORM_ORIGINAL_HARMONIC_MONOPOLE_ISOTROPIC_ROWS_R2

/-! True limits of the original physical metric inverse and
Lorentz density in the harmonic rest frame. Input is only the
actual convergence to Minkowski, not arbitrary inverse or volume
data. -/
namespace EMClassification
open Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem originalRestFlatMetric_det : originalRestFlatMetric.det=(-1:ℝ) := by
  unfold originalRestFlatMetric
  rw [Matrix.det_diagonal,Fin.prod_univ_four]
  norm_num

theorem originalRestFlatMetric_inverse : originalRestFlatMetric⁻¹=originalRestFlatMetric := by
  let η := originalRestFlatMetric
  have U : IsUnit η.det := by rw [show η=originalRestFlatMetric from rfl,originalRestFlatMetric_det];norm_num
  have E : η*η=1 := by
    unfold η originalRestFlatMetric
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  calc
    η⁻¹=1*η⁻¹ := (one_mul _).symm
    _=(η*η)*η⁻¹ := by rw [E]
    _=η := by rw [mul_assoc,Matrix.mul_nonsing_inv _ U,mul_one]

theorem original_actual_matrix_ray_tendsto_mul
    {α:Type*} (l:Filter α) (A B:α→Matrix Ix4 Ix4 ℝ) (a b:Matrix Ix4 Ix4 ℝ)
    (Ha:∀ i j,Tendsto (fun z=>A z i j) l (𝓝 (a i j)))
    (Hb:∀ i j,Tendsto (fun z=>B z i j) l (𝓝 (b i j))) (i j:Ix4) :
    Tendsto (fun z=>(A z*B z) i j) l (𝓝 ((a*b) i j)) := by
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum Finset.univ fun k _=>(Ha i k).mul (Hb k j)

theorem original_actual_Lorentz_ray_inverse_volume_limits
    {α:Type*} (l:Filter α) (g:Cov2) (x:α→SpaceTimeModel)
    (G:∀ i j:Ix4,Tendsto (fun z=>g (x z) i j) l (𝓝 (originalRestFlatMetric i j))) :
    (∀ i j:Ix4,Tendsto (fun z=>((g (x z))⁻¹) i j) l (𝓝 (originalRestFlatMetric i j))) ∧
    Tendsto (fun z=>chartVolumeDensity g (x z)) l (𝓝 (1:ℝ)) := by
  let η := originalRestFlatMetric
  let A := fun z=>g (x z)
  have H : Tendsto A l (𝓝 η) := tendsto_pi_nhds.2 fun i=>tendsto_pi_nhds.2 fun j=>G i j
  have Cdet : Continuous (Matrix.det : Matrix Ix4 Ix4 ℝ→ℝ) := by
    change Continuous (fun p : Matrix Ix4 Ix4 ℝ => p.det)
    simp only [Matrix.det_apply']
    fun_prop
  have D : Tendsto (fun z=>(A z).det) l (𝓝 η.det) :=
    Cdet.continuousAt.tendsto.comp H
  have invD : Tendsto (fun z=>(A z).det⁻¹) l (𝓝 η.det⁻¹) := D.inv₀ (by
    change originalRestFlatMetric.det≠0
    rw [originalRestFlatMetric_det]
    norm_num)
  constructor
  · intro i j
    let N := fun z=>(A z).updateRow j (Pi.single i 1)
    let M := η.updateRow j (Pi.single i 1)
    have NH : Tendsto N l (𝓝 M) := by
      apply tendsto_pi_nhds.2
      intro a
      apply tendsto_pi_nhds.2
      intro b
      by_cases e:a=j
      · simp only [N,M,Matrix.updateRow_apply,e,ite_true]
        exact tendsto_const_nhds
      · simpa only [N,M,Matrix.updateRow_apply,e,ite_false] using G a b
    have J : Tendsto (fun z=>(N z).det) l (𝓝 M.det) :=
      Cdet.continuousAt.tendsto.comp NH
    have point (z:α) : ((A z)⁻¹) i j=(A z).det⁻¹*(N z).det := by
      rw [Matrix.inv_def,Ring.inverse_eq_inv]
      change (A z).det⁻¹*(A z).adjugate i j=_
      rw [Matrix.adjugate_apply]
    have I : η⁻¹=η := originalRestFlatMetric_inverse
    have IP : (η⁻¹) i j=η.det⁻¹*M.det := by
      rw [Matrix.inv_def,Ring.inverse_eq_inv]
      change η.det⁻¹*η.adjugate i j=_
      rw [Matrix.adjugate_apply]
    have ηpoint : η i j=η.det⁻¹*M.det :=
      (congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) I.symm).trans IP
    change Tendsto (fun z=>((A z)⁻¹) i j) l (𝓝 (η i j))
    rw [ηpoint]
    exact (invD.mul J).congr fun z=>(point z).symm
  · have D' : Tendsto (fun z=>(g (x z)).det) l (𝓝 (-1:ℝ)) := by
      change Tendsto (fun z=>(A z).det) l _
      rw [←originalRestFlatMetric_det]
      exact D
    have C := (Real.continuous_sqrt.comp continuous_abs).continuousAt.tendsto.comp D'
    simpa only [Function.comp_def,chartVolumeDensity,abs_neg,abs_one,Real.sqrt_one] using C

end
end EMClassification
#print axioms EMClassification.originalRestFlatMetric_inverse
#print axioms EMClassification.original_actual_Lorentz_ray_inverse_volume_limits
