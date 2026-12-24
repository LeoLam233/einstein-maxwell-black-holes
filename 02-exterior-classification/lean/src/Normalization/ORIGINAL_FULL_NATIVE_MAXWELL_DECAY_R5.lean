import TOD2_NORM_REAL_TAIL_MAXWELL_NATIVE_CUT_COST_R2
import TOD2_NORM_ORIGINAL_FAR_MAXWELL_SPATIAL_PAIR_R2
import TOD2_NORM_ACTUAL_PHASE_MATRIX_READ_R5
import TOD2_NORM_ACTUAL_PLANAR_PHI_GRADIENT_DECAY_R4

/-! True physical falloff in every native Faraday and dual
slot, including the spatial slots required by the same
orthonormal-frame helicity. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4820
set_option maxHeartbeats 4650000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V4 M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_real_both_native_Maxwell_all_slots_decay
    (H:ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∃C>0,∀z:V4,R<‖(normOriginalTailFrame.symm z).2‖→
      let radius := ‖(normOriginalTailFrame.symm z).2‖
      let G : Cov2 := H.normRealTailWrittenTensor H.g
      let F : Cov2 := H.normRealTailWrittenTensor H.F
      ∀i j:Ix4,|F z i j|≤C*radius^(-1-H.selectedEnd.exponent/2:ℝ) ∧
         |writtenFixedHodge G F 1 z i j|≤C*radius^(-1-H.selectedEnd.exponent/2:ℝ) := by
  obtain ⟨R₁,r₁,C₁,c₁,normal⟩ := H.norm_real_native_Maxwell_on_original_cut_decay
  obtain ⟨R₂,r₂,C₂,c₂,space⟩ := H.norm_local_fixed_both_Maxwell_spatial_pair_price
  obtain ⟨R₃,r₃,floor⟩ := H.tailSpatial_floor
  let R := max R₁ (max R₂ R₃)
  let C := max C₁ C₂
  refine ⟨R,r₂.trans ((le_max_left _ _).trans (le_max_right _ _)),C,c₁.trans_le (le_max_left _ _),?_⟩
  intro z far
  let x := (normOriginalTailFrame.symm z).2
  let z₀ := normOriginalTailFrame (0,x)
  let G : Cov2 := H.normRealTailWrittenTensor H.g
  let F : Cov2 := H.normRealTailWrittenTensor H.F
  let B : Cov2 := writtenFixedHodge G F 1
  have zEq : normOriginalTailFrame.symm z₀=(0,x) := normOriginalTailFrame.symm_apply_apply _
  have Gm : G z=G z₀ := by unfold G ClassificationInput.normRealTailWrittenTensor; rw [zEq]
  have Fm : F z=F z₀ := by unfold F ClassificationInput.normRealTailWrittenTensor; rw [zEq]
  have Bm : B z=B z₀ := by
    funext i j
    unfold B
    rw [writtenFixedHodge_eq_physical,writtenFixedHodge_eq_physical,Gm,Fm]
  change ∀i j, |F z i j|≤_ ∧ |B z i j|≤_
  rw [Fm,Bm]
  let c := H.selectedEnd.ι x
  let e := extChartAt STModel c
  let P := H.normRealTailChart c
  let g : Cov2 := coordTensor H.g c
  let f : Cov2 := coordTensor H.F c
  let L : E→L[ℝ]V4 := normOriginalTailFrame.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let J := fluxTransferMatrix (fderiv ℝ P z₀)
  let s : ℝ := if 0<J.det then 1 else -1
  have fs : R₃<‖x‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt far
  have xfar : H.R<‖(normOriginalTailFrame.symm z₀).2‖ := by rw [zEq]; exact r₃.trans_lt fs
  have hp : H.tailSweep (normOriginalTailFrame.symm z₀)∈e.source := by
    rw [zEq]
    change H.flow.eval 0 c∈e.source
    rw [H.flow.zero]
    exact mem_extChartAt_source c
  have ht : P z₀∈e.target := e.map_source hp
  have surface (y:E) : P (normOriginalTailFrame (0,y))=H.endMap c y := by
    unfold P ClassificationInput.normRealTailChart
    rw [normOriginalTailFrame.symm_apply_apply]
    change e (H.flow.eval 0 (H.selectedEnd.ι y))=_
    rw [H.flow.zero]
    rfl
  have Pdiff := (H.norm_real_tailChart_CTop c z₀ xfar hp).differentiableAt (by simp)
  have words (u:E) : fderiv ℝ P z₀ (L u)=fderiv ℝ (H.endMap c) x u := by
    have q := (Pdiff.hasFDerivAt.comp x L.hasFDerivAt).fderiv
    have comp : P ∘ L=H.endMap c := funext surface
    rw [comp] at q
    exact (congrArg (fun A:E→L[ℝ]V4=>A u) q).symm
  have nond : J.det≠0 := H.norm_real_tailChart_matrix_nonsingular c z₀ xfar
    (by rw [zEq];exact floor x fs) hp
  have gl : G z₀=Jᵀ*g (P z₀)*J :=
    H.norm_real_tailChart_matrix_pull H.g H.metric_stationary c z₀ xfar hp
  have fl : F z₀=Jᵀ*f (P z₀)*J :=
    H.norm_real_tailChart_matrix_pull H.F H.field_stationary c z₀ xfar hp
  have bl : B z₀=Jᵀ*writtenFixedHodge g f s (P z₀)*J := by
    have e := (norm_chart_hodge_signed_actual_matrix_germ (g (P z₀)) (G z₀) (f (P z₀))
      (F z₀) J (actualWritten_lorentz_det_negative H.g H.lorentz c ht) nond gl fl).2.2
    calc
      _=physicalPointDual (G z₀) (F z₀) 1 := writtenFixedHodge_eq_physical G F 1 z₀
      _=Jᵀ*physicalPointDual (g (P z₀)) (f (P z₀)) s*J := e
      _=_ := by rw [writtenFixedHodge_eq_physical g f s (P z₀)]
  have ss : s=1∨s= -1 := by by_cases xh:0<J.det <;> simp [s,xh]
  have SkF (i j:Ix4) : F z₀ i j= -F z₀ j i := by
    unfold F ClassificationInput.normRealTailWrittenTensor normRealFlowCutTensor
    let p := H.selectedEnd.ι (normOriginalTailFrame.symm z₀).2
    generalize ((normOriginalTailFrame.symm (eAxis i)).1 • H.T p+
      (mfderiv CutModel STModel H.selectedEnd.ι (normOriginalTailFrame.symm z₀).2)
        (normOriginalTailFrame.symm (eAxis i)).2)=u
    generalize ((normOriginalTailFrame.symm (eAxis j)).1 • H.T p+
      (mfderiv CutModel STModel H.selectedEnd.ι (normOriginalTailFrame.symm z₀).2)
        (normOriginalTailFrame.symm (eAxis j)).2)=v
    change H.F p u v= -H.F p v u
    have A := H.F_alt p (u+v)
    simp only [map_add,_root_.add_apply] at A
    linarith only [A,H.F_alt p u,H.F_alt p v]
  have SkB (i j:Ix4) : B z₀ i j= -B z₀ j i := writtenFixedHodge_skew G F 1 z₀ i j
  let W := ‖x‖^(-1-H.selectedEnd.exponent/2:ℝ)
  have W₀ : 0≤W := Real.rpow_nonneg (norm_nonneg _) _
  have rF (i:Ix3) : L (endUnitAxis i)= eAxis i.succ := by
    apply normOriginalTailFrame.symm.injective
    exact (normOriginalTailFrame.symm_apply_apply _).trans (norm_cartesianWrittenTail_actual_spatial_axis i).symm
  have time (j:Ix3) : |F z₀ 0 j.succ|≤C*W ∧ |B z₀ 0 j.succ|≤C*W := by
    have q := normal x ((le_max_left _ _).trans_lt far) (endUnitAxis j) (norm_original_cartesian_axis_has_unit_norm j).le
    change |chartB F z₀ (eAxis 0) (L (endUnitAxis j))|≤C₁*W ∧
      |chartB B z₀ (eAxis 0) (L (endUnitAxis j))|≤C₁*W at q
    rw [rF,chartB_axes,chartB_axes] at q
    have w := mul_le_mul_of_nonneg_right (show C₁≤C from le_max_left _ _) W₀
    exact ⟨q.1.trans w,q.2.trans w⟩
  have spatial (i j:Ix3) : |F z₀ i.succ j.succ|≤C*W ∧ |B z₀ i.succ j.succ|≤C*W := by
    rw [fl,bl]
    rw [fluxTransferMatrix_pair,fluxTransferMatrix_pair,←rF i,←rF j,words,words,surface x]
    have q := space x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt far)
      s ss (endUnitAxis i) (endUnitAxis j) (norm_original_cartesian_axis_has_unit_norm i).le
      (norm_original_cartesian_axis_has_unit_norm j).le
    have w := mul_le_mul_of_nonneg_right (show C₂≤C from le_max_right _ _) W₀
    exact ⟨q.1.trans w,q.2.trans w⟩
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · have a : F z₀ 0 0=0 := by linarith only [SkF 0 0]
    have b : B z₀ 0 0=0 := by linarith only [SkB 0 0]
    rw [a,b,abs_zero]
    exact ⟨mul_nonneg (c₁.le.trans (le_max_left _ _)) W₀,mul_nonneg (c₁.le.trans (le_max_left _ _)) W₀⟩
  · exact time j
  · rw [SkF i.succ 0,SkB i.succ 0,abs_neg,abs_neg]
    exact time i
  · exact spatial i j

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_real_both_native_Maxwell_all_slots_decay
