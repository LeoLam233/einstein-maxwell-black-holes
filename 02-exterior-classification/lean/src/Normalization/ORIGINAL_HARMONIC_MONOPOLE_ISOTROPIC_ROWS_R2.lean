import TOD2_NORM_ACTUAL_HARMONIC_DENSITIZED_INVERSE_DERIVATIVE_R2

/-! C30R L2853–L2857: the actual harmonic density divergence in
the three original remote directions identifies the genuine
monopole with one pure mass parameter. No inverse model mass is
substituted for the original chart's monopole. -/
namespace EMClassification
open Set Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

def originalRestFlatMetric : Matrix Ix4 Ix4 ℝ :=
  Matrix.diagonal ![-1,1,1,1]

def originalRestMonopoleTrace (B:Matrix Ix4 Ix4 ℝ) : ℝ :=
  ∑ k:Ix4,(originalRestFlatMetric*B) k k

def originalRestHarmonicMonopoleRow (B:Matrix Ix4 Ix4 ℝ) (i j:Ix4) : ℝ :=
  (originalRestFlatMetric*B*originalRestFlatMetric) i j-
    originalRestMonopoleTrace B/2*originalRestFlatMetric i j

theorem original_harmonic_far_ray_divergence_removes_monopole_rows
    (g:Cov2) (B:Matrix Ix4 Ix4 ℝ) (x:Fin 3→ℕ→SpaceTimeModel) (R:ℕ→ℝ)
    (harm:∀ (a:Fin 3) (j:Ix4) (n:ℕ),
      (∑ i:Fin 3,chartPartial (fun y=>originalHarmonicDensityInverse g y i.succ j)
        (x a n) i.succ)=0)
    (reading:∀ (a:Fin 3) (j:Ix4),
      Tendsto (fun n=>R n*(∑ i:Fin 3,
        chartPartial (fun y=>originalHarmonicDensityInverse g y i.succ j) (x a n) i.succ))
        atTop (𝓝 (originalRestHarmonicMonopoleRow B a.succ j))) :
    ∀ (a:Fin 3) (j:Ix4),originalRestHarmonicMonopoleRow B a.succ j=0 := by
  intro a j
  exact tendsto_nhds_unique (reading a j) (tendsto_const_nhds.congr fun n=>by rw [harm,mul_zero])

theorem original_harmonic_spatial_rows_force_single_mass_monopole
    (B:Matrix Ix4 Ix4 ℝ) (S:∀ i j,B i j=B j i)
    (H:∀ (a:Fin 3) (j:Ix4),originalRestHarmonicMonopoleRow B a.succ j=0) :
    (∀ i:Fin 3,B 0 i.succ=0 ∧ B i.succ 0=0) ∧
    (∀ i j:Fin 3,B i.succ j.succ=if i=j then B 0 0 else 0) := by
  let b := originalRestMonopoleTrace B
  have R1 : B 1 1=b/2 := by
    have E := H 0 (1:Ix4)
    norm_num [originalRestHarmonicMonopoleRow,originalRestFlatMetric,Matrix.diagonal_mul,
      Matrix.mul_diagonal,show (0:Fin 3).succ=(1:Ix4) from rfl] at E
    change B 1 1-b/2=0 at E
    linarith only [E]
  have R2 : B 2 2=b/2 := by
    have E := H 1 (2:Ix4)
    norm_num [originalRestHarmonicMonopoleRow,originalRestFlatMetric,Matrix.diagonal_mul,
      Matrix.mul_diagonal,show (1:Fin 3).succ=(2:Ix4) from rfl] at E
    change B 2 2-b/2=0 at E
    linarith only [E]
  have R3 : B 3 3=b/2 := by
    have E := H 2 (3:Ix4)
    norm_num [originalRestHarmonicMonopoleRow,originalRestFlatMetric,Matrix.diagonal_mul,
      Matrix.mul_diagonal,show (2:Fin 3).succ=(3:Ix4) from rfl] at E
    change B 3 3-b/2=0 at E
    linarith only [E]
  have T : b= -B 0 0+B 1 1+B 2 2+B 3 3 := by
    unfold b originalRestMonopoleTrace originalRestFlatMetric
    simp [Fin.sum_univ_four,Matrix.diagonal_mul]
  have m : b/2=B 0 0 := by linarith only [T,R1,R2,R3]
  have tm (i:Fin 3) : B i.succ 0=0 := by
    have E := H i (0:Ix4)
    fin_cases i <;> norm_num [originalRestHarmonicMonopoleRow,originalRestFlatMetric,
      Matrix.diagonal_mul,Matrix.mul_diagonal] at E ⊢ <;> linarith only [E]
  refine ⟨fun i=>⟨(S 0 i.succ).trans (tm i),tm i⟩,?_⟩
  intro i j
  have E := H i j.succ
  fin_cases i <;> fin_cases j <;>
    norm_num [originalRestHarmonicMonopoleRow,originalRestFlatMetric,
      Matrix.diagonal_mul,Matrix.mul_diagonal] at E ⊢ <;>
    first | exact (R1.trans m) | exact (R2.trans m) | exact (R3.trans m) | linarith only [E]

end
end EMClassification
#print axioms EMClassification.original_harmonic_far_ray_divergence_removes_monopole_rows
#print axioms EMClassification.original_harmonic_spatial_rows_force_single_mass_monopole
