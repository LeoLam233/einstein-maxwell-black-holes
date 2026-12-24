import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_REGISTERED_CURRENT
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_CURRENT_PIOLA_R2
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_FLUX_DERIVATIVE_R4
import TOD4_HORIZONTAL_CONTACT_ACTUAL_PHYSICAL_WEAK_PRODUCER_R3

/-! The physical maximal graph residual is precisely the
pressure-jet expression used in the Hölder algebra.
Here Q_i is its original volume-weighted numerator,
and the derivative of P^{-1/2} is read from the same P. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFilling_true_pressure_jet_derivative
    (Q P : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (Dq : DifferentiableAt ℝ Q x) (Dp : DifferentiableAt ℝ P x) (P₀ : 0<P x) :
    let r := (Real.sqrt (P x))⁻¹
    chartDirectional (endUnitAxis i) (fun y=>Q y/Real.sqrt (P y)) x =
      chartDirectional (endUnitAxis i) Q x*r+
        Q x*((-(1/2:ℝ))*r^3)*chartDirectional (endUnitAxis i) P x := by
  intro r
  let a := endUnitAxis i
  let l := fun t : ℝ=>normCutLine x a t
  have l0 : l 0=x := by simp [l,normCutLine]
  have q : HasDerivAt (Q∘l) (chartDirectional a Q x) 0 :=
    norm_cut_line_derivative Q (A:=a) Dq
  have p : HasDerivAt (P∘l) (chartDirectional a P x) 0 :=
    norm_cut_line_derivative P (A:=a) Dp
  have p0 : (P∘l) 0=P x := by change P (l 0)=_;rw [l0]
  have hp := (Real.hasDerivAt_sqrt ((p0.symm ▸ P₀).ne')).comp 0 p
  have sq := q.div hp (by rw [Function.comp_apply,p0]; exact (Real.sqrt_pos.mpr P₀).ne')
  have S : DifferentiableAt ℝ (fun y=>Real.sqrt (P y)) x := Dp.sqrt P₀.ne'
  have I : DifferentiableAt ℝ (fun y=>(Real.sqrt (P y))⁻¹) x :=
    (differentiableAt_inv (Real.sqrt_pos.mpr P₀).ne').comp x S
  have DS : DifferentiableAt ℝ (fun y=>Q y/Real.sqrt (P y)) x := by
    rw [show (fun y=>Q y/Real.sqrt (P y))=Q*(fun y=>(Real.sqrt (P y))⁻¹) from
      funext (fun y=>div_eq_mul_inv (Q y) (Real.sqrt (P y)))]
    exact Dq.mul I
  have rd := (norm_cut_line_derivative (fun y=>Q y/Real.sqrt (P y)) (A:=a) DS).unique sq
  change (fderiv ℝ (fun y=>Q y/Real.sqrt (P y)) x) a=_
  rw [rd]
  change (chartDirectional a Q x*Real.sqrt (P (l 0))-Q (l 0)*
    ((1/(2*Real.sqrt ((P∘l) 0)))*chartDirectional a P x))/(Real.sqrt (P (l 0)))^2=_
  rw [l0,p0]
  dsimp only [r]
  field_simp [(Real.sqrt_pos.mpr P₀).ne']
  ring

def actualFillingNativeGraphNumerator (G : Cov2) (p : GraphSlopeField)
    (r : SpaceModel→SpaceTimeModel) (i : Ix3) (y : SpaceModel) : ℝ :=
  Real.sqrt (-(G (r y)).det)*
    ((∑ j : Ix3,(G (r y))⁻¹ i.succ j.succ*p (r y) j)-(G (r y))⁻¹ i.succ 0)

theorem actualFilling_native_registered_divergence_reads_true_pressure_jets
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (G : B→Cov2) (r : B→SpaceModel→SpaceTimeModel) (p : B→GraphSlopeField)
    (q : B) (y : SpaceModel) (Y : y∈(A.chart q).target)
    (neg : ∀ z∈(A.chart q).target,(G q (r q z)).det<0)
    (p₀ : 0<stationaryGraphPressure (G q) (p q) (r q y))
    (dP : DifferentiableAt ℝ (fun z=>stationaryGraphPressure (G q) (p q) (r q z)) y)
    (dQ : ∀ i,DifferentiableAt ℝ (actualFillingNativeGraphNumerator (G q) (p q) (r q) i) y) :
    let P := fun z=>stationaryGraphPressure (G q) (p q) (r q z)
    let Q := actualFillingNativeGraphNumerator (G q) (p q) (r q)
    let R := (Real.sqrt (P y))⁻¹
    let ρ := actualHorizontalChartDensity (A.metric q) y
    actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent (A.metric q)
      (actualFillingRegisteredGraphCurrent A G r p q)) y/ρ=
      (∑ i : Ix3,(chartDirectional (endUnitAxis i) (Q i) y*R+
        Q i y*((-(1/2:ℝ))*R^3)*chartDirectional (endUnitAxis i) P y))/ρ := by
  intro P Q R ρ
  unfold actualSpatialCoordinateDivergence
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have germ :
      (fun z=>actualHorizontalChartDensity (A.metric q) z*
        actualFillingRegisteredGraphCurrent A G r p q z i)=ᶠ[𝓝 y]
      (fun z=>Q i z/Real.sqrt (P z)) := by
    filter_upwards [(A.chart q).open_target.eventually_mem Y] with z h
    have D := stationaryGraphFlux_original_formula (G q) (p q) (r q z) i (neg z h)
    have R₀ := (Real.sqrt_pos.mpr (A.metricPositive q z h)).ne'
    change actualHorizontalChartDensity (A.metric q) z*
      (stationaryGraphSpatialFlux (G q) (p q) (r q z) i/actualHorizontalChartDensity (A.metric q) z)=_
    rw [D]
    change actualHorizontalChartDensity (A.metric q) z*
      ((Q i z/Real.sqrt (P z))/actualHorizontalChartDensity (A.metric q) z)=_
    calc
      _ = ((Q i z/Real.sqrt (P z))/actualHorizontalChartDensity (A.metric q) z)*
          actualHorizontalChartDensity (A.metric q) z := mul_comm _ _
      _ = _ := div_mul_cancel₀ _ R₀
  change _=_
  refine (congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) germ.fderiv_eq).trans ?_
  exact actualFilling_true_pressure_jet_derivative (Q i) P y i (dQ i) dP p₀

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_pressure_jet_derivative
#print axioms EMClassification.Tod4.actualFilling_native_registered_divergence_reads_true_pressure_jets