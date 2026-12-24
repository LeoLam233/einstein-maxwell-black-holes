import TOD2_NORM_LOCAL_FIXED_ORIGINAL_FAR_MAXWELL_PRICE_R4
import TOD2_NORM_ACTUAL_PRODUCT_MAXWELL_CLOSED_R9

/-! The true old/product Maxwell contractions use the
physical falloff estimate on the original spacelike cut,
in the very same native coordinates that feed the Green identity. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4630
set_option maxHeartbeats 3400000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_real_native_Maxwell_on_original_cut_decay
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥H.R,∃C>0,∀x:E,R<‖x‖→∀u:E,‖u‖≤1→
      let z := normOriginalTailFrame (0,x)
      let p := normOriginalTailFrame (0,u)
      |H.normRealTailElectricContraction z p|≤C*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ) ∧
      |H.normRealTailMagneticContraction z p|≤C*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ) := by
  obtain ⟨R₀,r₀,C,c0,cost⟩ := H.norm_local_fixed_both_Maxwell_contraction_price
  obtain ⟨R₁,r₁,floor⟩ := H.tailSpatial_floor
  let R := max R₀ R₁
  refine ⟨R,r₁.trans (le_max_right _ _),C,c0,fun x hx u hu=>?_⟩
  intro z p
  let c := H.selectedEnd.ι x
  let e := extChartAt STModel c
  let P := H.normRealTailChart c
  let V := writtenGenerator H.flow c
  let g : Cov2 := coordTensor H.g c
  let F : Cov2 := coordTensor H.F c
  let g' : Cov2 := H.normRealTailWrittenTensor H.g
  let F' : Cov2 := H.normRealTailWrittenTensor H.F
  let J := fluxTransferMatrix (fderiv ℝ P z)
  let s := if 0<J.det then (1:ℝ) else -1
  have zRead : normOriginalTailFrame.symm z=(0,x) := normOriginalTailFrame.symm_apply_apply _
  have surface (y:E) : P (normOriginalTailFrame (0,y))=H.endMap c y := by
    unfold P ClassificationInput.normRealTailChart
    rw [normOriginalTailFrame.symm_apply_apply]
    change e (H.flow.eval 0 (H.selectedEnd.ι y))=_
    rw [H.flow.zero]
    rfl
  have xfar : H.R<‖(normOriginalTailFrame.symm z).2‖ := by
    rw [zRead]
    exact (r₁.trans (le_max_right _ _)).trans_lt hx
  have hp : H.tailSweep (normOriginalTailFrame.symm z)∈e.source := by
    rw [zRead]
    change H.flow.eval 0 c∈e.source
    rw [H.flow.zero]
    exact mem_extChartAt_source c
  have target : P z∈e.target := e.map_source hp
  have trueP : P z=H.endMap c x := surface x
  have T : V (P z)=chartForward c c (H.T c) := by
    rw [trueP]
    change writtenGenerator H.flow c (e c)=_
    have k := writtenGenerator_eq_actual H c (e c) (e.map_source (mem_extChartAt_source c))
    dsimp only at k
    rw [e.left_inv (mem_extChartAt_source c)] at k
    exact k
  have Pdiff := (H.norm_real_tailChart_CTop c z xfar hp).differentiableAt (by simp)
  let L : E→L[ℝ]V4 :=
    normOriginalTailFrame.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  have Read : fderiv ℝ P z p=fderiv ℝ (H.endMap c) x u := by
    have q := (Pdiff.hasFDerivAt.comp x L.hasFDerivAt).fderiv
    have composed : P ∘ L=H.endMap c := funext surface
    rw [composed] at q
    exact (congrArg (fun A:E→L[ℝ]V4=>A u) q).symm
  have nond : J.det≠0 := H.norm_real_tailChart_matrix_nonsingular c z xfar
    (by rw [zRead];exact floor x ((le_max_right _ _).trans_lt hx)) hp
  have gl : g' z=Jᵀ*g (P z)*J :=
    H.norm_real_tailChart_matrix_pull H.g H.metric_stationary c z xfar hp
  have fl : F' z=Jᵀ*F (P z)*J :=
    H.norm_real_tailChart_matrix_pull H.F H.field_stationary c z xfar hp
  have gd : writtenFixedHodge g' F' 1 z=Jᵀ*writtenFixedHodge g F s (P z)*J := by
    have clean := (norm_chart_hodge_signed_actual_matrix_germ (g (P z)) (g' z) (F (P z))
      (F' z) J (actualWritten_lorentz_det_negative H.g H.lorentz c target) nond gl fl).2.2
    calc
      _=physicalPointDual (g' z) (F' z) 1 := writtenFixedHodge_eq_physical g' F' 1 z
      _=Jᵀ*physicalPointDual (g (P z)) (F (P z)) s*J := clean
      _=_ := by rw [writtenFixedHodge_eq_physical g F s (P z)]
  have t := H.norm_real_tailChart_generator_exact c z xfar hp
  have er := norm_chart_time_contraction_from_actual_matrix P V F' F z t fl
  have dr := norm_chart_time_contraction_from_actual_matrix P V
    (writtenFixedHodge g' F' 1) (writtenFixedHodge g F s) z t gd
  have ss : s=1∨s= -1 := by by_cases xh:0<J.det <;> simp [s,xh]
  have raw := cost x ((le_max_left _ _).trans_lt hx) s ss u hu
  unfold ClassificationInput.normRealTailElectricContraction ClassificationInput.normRealTailMagneticContraction
  change |chartB F' z (eAxis 0) p|≤_ ∧ |chartB (writtenFixedHodge g' F' 1) z (eAxis 0) p|≤_
  rw [er,dr]
  change |chartB F (P z) (V (P z)) (fderiv ℝ P z p)|≤_ ∧
    |chartB (writtenFixedHodge g F s) (P z) (V (P z)) (fderiv ℝ P z p)|≤_
  rw [T,Read,trueP]
  exact raw

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_real_native_Maxwell_on_original_cut_decay
