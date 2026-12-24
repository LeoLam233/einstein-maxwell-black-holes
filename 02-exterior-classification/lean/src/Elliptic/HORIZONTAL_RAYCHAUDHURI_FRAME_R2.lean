import TOD4_RAYCHAUDHURI_SAME_NORMAL_R4
import TOD4_GRAPH_ACTUAL_FRAME_SPLIT_R2
import TOD4_HORIZONTAL_GAUSS_CONTORSION_R2

/-! The Raychaudhuri scalar is read in the same true adapted
Lorentz frame, with the nonsymmetric horizontal normal derivative
and the acceleration column retained. C30R §6.3. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.PairedGeometry
open scoped Topology BigOperators ContDiff
noncomputable section

theorem chartCLMTrace_in_actual_frame
    (G : Cov2) (x : SpaceTimeModel) (e : Ix4 → SpaceTimeModel)
    (orth : ∀ i j, chartB G x (e i) (e j) = normDFrame i j)
    (A : SpaceTimeModel →L[ℝ] SpaceTimeModel) :
    chartCLMTrace A = ∑ i : Ix4,normFrameSign i*chartB G x (e i) (A (e i)) := by
  rw [chartCLMTrace_slots]
  exact norm_frame_trace_reads_actual_connection G x e orth A.toLinearMap

theorem actualUnitNormal_nabla_is_horizontal
    (G : Cov2) (n : SpaceTimeModel → SpaceTimeModel) (x u : SpaceTimeModel)
    (M : MetricConnectionAt G x) (hn : DifferentiableAt ℝ n x)
    (hUnit : ∀ᶠ y in 𝓝 x,chartB G y (n y) (n y) = -1) :
    chartB G x (n x) (chartCovariantVectorSlot G n x u) = 0 := by
  have hd := trueAmbientMetric_pairDiff G x u M n n hn hn
  have he : (fun y => chartB G y (n y) (n y)) =ᶠ[𝓝 x] fun _ => (-1:ℝ) := hUnit
  have hc : fderiv ℝ (fun _ : SpaceTimeModel => (-1:ℝ)) x = 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) (-1:ℝ) x).fderiv
  rw [he.fderiv_eq,hc,zero_apply] at hd
  change 0 = chartB G x (chartCovariantVectorSlot G n x u) (n x) +
    chartB G x (n x) (chartCovariantVectorSlot G n x u) at hd
  rw [M.symm (chartCovariantVectorSlot G n x u) (n x)] at hd
  linarith only [hd]

theorem actualHorizontalNormal_traces
    (hDim : Module.finrank ℝ SpaceTimeModel = 4)
    (G : Cov2) (x : SpaceTimeModel) (e : Ix4 → SpaceTimeModel)
    (orth : ∀ i j, chartB G x (e i) (e j) = normDFrame i j)
    (M : MetricConnectionAt G x) (A : SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (K : M3) (N : ℝ) (c : V3)
    (hK : ∀ i j,K i j = K j i)
    (hN : ∀ u, chartB G x (e 0) (A u) = 0)
    (hSlots : ∀ i j : Ix3, chartB G x (A (e i.succ)) (e j.succ) =
        K i j+(N/2)*horizontalCurvatureMatrix c i j) :
    chartCLMTrace A = (∑ i:Ix3,K i i) ∧
      chartCLMTrace (A.comp A) = matrixSq K-N^2*sq3 c/2 := by
  let L := fun i j : Ix3 => K i j + (N/2)*horizontalCurvatureMatrix c i j
  have hL (i j : Ix3) : chartB G x (e j.succ) (A (e i.succ)) = L i j :=
    (M.symm _ _).trans (hSlots i j)
  have hdiag (i : Ix3) : L i i = K i i := by
    fin_cases i <;> simp [L,horizontalCurvatureMatrix]
  constructor
  · rw [chartCLMTrace_in_actual_frame G x e orth A,Fin.sum_univ_succ,hN]
    simp only [mul_zero,zero_add, normFrameSign,Fin.succ_ne_zero,ite_false,one_mul,hL,hdiag]
  · have entry (i : Ix3) : chartB G x (e i.succ) ((A.comp A) (e i.succ)) =
        ∑ j : Ix3,L i j*L j i := by
      have hDecomp : A (e i.succ) = ∑ j : Ix3,L i j • e j.succ := by
        have hh := actualNormalFrame_decompose hDim G x e orth (A (e i.succ))
        simpa only [hN,neg_zero,zero_smul,zero_add,hL] using hh
      simp only [ContinuousLinearMap.comp_apply]
      nth_rewrite 1 [hDecomp]
      simp only [map_sum,map_smul,smul_eq_mul,hL]
    rw [chartCLMTrace_in_actual_frame G x e orth (A.comp A),Fin.sum_univ_succ]
    simp only [ContinuousLinearMap.comp_apply] at hN ⊢
    have hz : chartB G x (e 0) (A (A (e 0))) = 0 := hN _
    simp only [hz,mul_zero,zero_add,normFrameSign,Fin.succ_ne_zero,ite_false,one_mul]
    exact (Finset.sum_congr rfl (fun i _ => entry i)).trans (actualHorizontalNormalSquare K N c hK)

theorem actualHorizontallyMaximal_raychaudhuri
    (hDim : Module.finrank ℝ SpaceTimeModel = 4)
    (G : Cov2) (n : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (e : Ix4 → SpaceTimeModel) (he : e 0 = n x)
    (orth : ∀ i j, chartB G x (e i) (e j) = normDFrame i j)
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (hn : ContDiffAt ℝ (1+1) n x)
    (hng : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ n y)
    (hUnit : ∀ᶠ y in 𝓝 x,chartB G y (n y) (n y) = -1)
    (hMax : chartVectorDivergence G n =ᶠ[𝓝 x] fun _ => (0:ℝ))
    (K : M3) (N : ℝ) (c : V3)
    (hK : ∀ i j,K i j = K j i)
    (hSlots : ∀ i j : Ix3,chartB G x (chartCovariantVectorSlot G n x (e i.succ)) (e j.succ) =
      K i j+(N/2)*horizontalCurvatureMatrix c i j) :
    chartVectorDivergence G (fun y => chartCovariantVectorSlot G n y (n y)) x =
      matrixSq K-N^2*sq3 c/2 + (∑ i : Ix4,∑ j : Ix4,ricci G x i j*n x i*n x j) := by
  let A := chartCovariantVectorSlot G n
  have hN (u : SpaceTimeModel) : chartB G x (e 0) (A x u) = 0 := by
    rw [he]
    exact actualUnitNormal_nabla_is_horizontal G n x u M (hn.differentiableAt (by decide)) hUnit
  have hS := (actualHorizontalNormal_traces hDim G x e orth M (A x) K N c hK hN hSlots).2
  have hR := actualRaychaudhuri_same_connection G n x M near hn hng
  have hZero : fderiv ℝ (fun _ : SpaceTimeModel => (0:ℝ)) x = 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv
  dsimp only at hR
  rw [hMax.fderiv_eq,hZero,zero_apply,zero_add,hS] at hR
  exact hR

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.chartCLMTrace_in_actual_frame
#print axioms EMClassification.Tod4.actualUnitNormal_nabla_is_horizontal
#print axioms EMClassification.Tod4.actualHorizontalNormal_traces
#print axioms EMClassification.Tod4.actualHorizontallyMaximal_raychaudhuri