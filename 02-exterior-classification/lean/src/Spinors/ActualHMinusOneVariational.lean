import TOD4_GRAPH_ACTUAL_CLOSED_VARIATIONAL_INVERSE_R4

/-! The original mean-zero scalar graph inverse with a true H⁻¹
load: the source consists of one L² scalar and one L² divergence
slot, taken against the same function/gradient Hilbert graph
and the same physical measure. This is the variational load that
arises from the localized Dirac-square equation, not an L² source
assumption on the annihilator's first derivatives. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory Tod4
open scoped Topology
noncomputable section

variable {X F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def actualHMinusOneLoad (μ : Measure X)
    (D : Submodule ℝ (StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)))
    (f : Lp ℝ 2 μ) (G : Lp F 2 μ) :
    StationaryGraphCompleted D→L[ℝ] ℝ :=
  -((innerSL ℝ f).comp (stationaryGraphCompleteScalar D)+
    (innerSL ℝ G).comp (stationaryGraphCompleteGradient D))

omit [CompleteSpace F] in
theorem actualHMinusOneLoad_read (μ : Measure X)
    (D : Submodule ℝ (StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)))
    (f : Lp ℝ 2 μ) (G : Lp F 2 μ) (v : StationaryGraphCompleted D) :
    actualHMinusOneLoad μ D f G v =
      -((∫ x,inner ℝ (f x) (stationaryGraphCompleteScalar D v x) ∂μ)+
        (∫ x,inner ℝ (G x) (stationaryGraphCompleteGradient D v x) ∂μ)) := by
  change -(inner ℝ f (stationaryGraphCompleteScalar D v)+
    inner ℝ G (stationaryGraphCompleteGradient D v))=_
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]

theorem actualClosedGraph_weak_inverse_HMinusOne
    (μ : Measure X)
    (D : Submodule ℝ (StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)))
    (A : X→F→L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    (C κ : ℝ) (C₀ : 0≤C) (κ₀ : 0<κ)
    (hC : ∀ᵐ x ∂μ, ‖A x‖≤C)
    (hEll : ∀ᵐ x ∂μ, ∀ v : F, κ*‖v‖^2 ≤ inner ℝ (A x v) v)
    (hKernel : ∀ u : StationaryGraphCompleted D,stationaryGraphCompleteGradient D u=0→u=0)
    (hApprox : ∀ δ>0,∃ K : Submodule ℝ (Lp ℝ 2 μ),∃ _ : FiniteDimensional ℝ K,
      ∀ u : StationaryGraphCompleted D,‖u‖≤1→∃ v : K,‖stationaryGraphCompleteScalar D u-(v:Lp ℝ 2 μ)‖≤δ)
    (f : Lp ℝ 2 μ) (G : Lp F 2 μ) :
    ∃ P>0,∃! u : StationaryGraphCompleted D,
      (∀ v : StationaryGraphCompleted D,
        (∫ x,inner ℝ (A x (stationaryGraphCompleteGradient D u x))
          (stationaryGraphCompleteGradient D v x) ∂μ) =
        -((∫ x,inner ℝ (f x) (stationaryGraphCompleteScalar D v x) ∂μ)+
          (∫ x,inner ℝ (G x) (stationaryGraphCompleteGradient D v x) ∂μ))) ∧
      ‖u‖≤(P^2/κ)*‖actualHMinusOneLoad μ D f G‖ := by
  let d := stationaryGraphCompleteGradient D
  let l := stationaryGraphCompleteScalar D
  let Ac := stationaryGraphL2Coefficient μ A hA C C₀ hC
  let L := actualHMinusOneLoad μ D f G
  obtain ⟨P,hP,hPoincare⟩ := stationaryGraph_meanZero_Poincare_of_closed_graph l d
    (stationaryGraph_complete_norm D) (stationaryGraphComplete_actual_graph_closed D) hKernel hApprox
  have hEll' (v : Lp F 2 μ) : κ*‖v‖^2 ≤ inner ℝ (Ac v) v :=
    stationaryGraphL2Coefficient_elliptic μ A hA C κ C₀ hC hEll v
  obtain ⟨u,hu,hUnique⟩ := stationaryGraph_meanZero_weak_inverse d Ac P κ hP κ₀ hPoincare hEll' L
  have hAc (v w : StationaryGraphCompleted D) :
      inner ℝ (Ac (d v)) (d w)=∫ x,inner ℝ (A x (d v x)) (d w x) ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [stationaryGraphL2Coefficient_ae_read μ A hA C C₀ hC (d v)] with x hx
    rw [hx]
  have E (v w : StationaryGraphCompleted D) :
      (∫ x,inner ℝ (A x (d v x)) (d w x) ∂μ)=
        -((∫ x,inner ℝ (f x) (l w x) ∂μ)+(∫ x,inner ℝ (G x) (d w x) ∂μ)) ↔
      inner ℝ (Ac (d v)) (d w)=L w := by
    rw [hAc,actualHMinusOneLoad_read]
  exact ⟨P,hP,u,⟨fun w=>(E u w).mpr (hu.1 w),hu.2⟩,
    fun v hv=>hUnique v ⟨fun w=>(E v w).mp (hv.1 w),hv.2⟩⟩

#print axioms actualHMinusOneLoad_read
#print axioms actualClosedGraph_weak_inverse_HMinusOne
end
end EMClassification.Tod3.SpinWeak
