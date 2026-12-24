import TOD2_NORM_ACTUAL_RAW_NULL_BASE_EXACT_R4

/-! The native stationary metric row/column collection is a
single bounded linear readout of the raw (f,b,h) phase. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 3300000

def normActualRawPhaseNativeLinear : NormStationaryRawPhase→L[ℝ]NormNativePhaseEntries :=
  let lf : NormStationaryRawPhase→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let tail : NormStationaryRawPhase→L[ℝ]((Fin 3→ℝ)×(Fin 3→Fin 3→ℝ)) :=
    ContinuousLinearMap.snd ℝ ℝ _
  let lb : NormStationaryRawPhase→L[ℝ](Fin 3→ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp tail
  let lh : NormStationaryRawPhase→L[ℝ](Fin 3→Fin 3→ℝ) := (ContinuousLinearMap.snd ℝ _ _).comp tail
  let readB := fun i:Ix3=>(ContinuousLinearMap.proj i : (Fin 3→ℝ)→L[ℝ]ℝ).comp lb
  let readH := fun i j:Ix3=>(ContinuousLinearMap.proj j : (Fin 3→ℝ)→L[ℝ]ℝ).comp
    ((ContinuousLinearMap.proj i : (Fin 3→Fin 3→ℝ)→L[ℝ](Fin 3→ℝ)).comp lh)
  ContinuousLinearMap.pi fun i:Ix4=>ContinuousLinearMap.pi fun j:Ix4=>
    Fin.cases (Fin.cases (-lf) readB j) (fun i=>Fin.cases (readB i) (readH i) j) i

theorem norm_actual_raw_phase_native_matrix_read
    (p:NormStationaryRawPhase) :
    normActualRawPhaseNativeLinear p=normStationaryRawNativeMetric p := by
  funext i j
  refine Fin.cases ?_ (fun a=>?_) i
  · exact Fin.cases rfl (fun _=>rfl) j
  · exact Fin.cases rfl (fun _=>rfl) j

theorem norm_actual_raw_phase_native_value_first_words
    (p:SpaceModel→NormStationaryRawPhase) (x u:SpaceModel)
    (R:DifferentiableAt ℝ p x) (W₀ W₁:ℝ)
    (V:‖p x-normStationaryRawNullBase‖≤W₀)
    (D:‖fderiv ℝ p x u‖≤W₁) :
    let L := normActualRawPhaseNativeLinear
    let T := fun y=>normStationaryRawNativeMetric (p y)
    DifferentiableAt ℝ T x ∧
      ‖T x-normStationaryRawNativeMetric normStationaryRawNullBase‖≤‖L‖*W₀ ∧
      ‖fderiv ℝ T x u‖≤‖L‖*W₁ := by
  intro L T
  have id : T=L ∘ p := funext (fun y=>(norm_actual_raw_phase_native_matrix_read (p y)).symm)
  have e : normStationaryRawNativeMetric normStationaryRawNullBase=L normStationaryRawNullBase :=
    (norm_actual_raw_phase_native_matrix_read normStationaryRawNullBase).symm
  have DT := L.hasFDerivAt.comp x R.hasFDerivAt
  rw [id,e]
  refine ⟨DT.differentiableAt,?_ ,?_⟩
  · change ‖L (p x)-L normStationaryRawNullBase‖≤_
    rw [←map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left V (norm_nonneg _))
  · rw [DT.fderiv]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left D (norm_nonneg _))

end
end EMClassification
#print axioms EMClassification.norm_actual_raw_phase_native_matrix_read
#print axioms EMClassification.norm_actual_raw_phase_native_value_first_words
