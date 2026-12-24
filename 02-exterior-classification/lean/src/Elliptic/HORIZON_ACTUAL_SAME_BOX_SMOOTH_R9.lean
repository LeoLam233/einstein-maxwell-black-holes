import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_SAME_AFFINE_R7
import TOD4_HORIZON_ACTUAL_RAW_C2_BOX_R2
import TOD4_HORIZON_ACTUAL_ORIGINAL_MATERIAL_H2
import TOD4_HORIZON_ACTUAL_ORIGINAL_AFFINE_WEAK
import TOD4_GRAPH_APPENDIX_ACTUAL_READ_C1_SLOPES_R4

/-! Appendix A smoothness on the original physical
zero-area horizon box and original lower graph D.b. -/
namespace EMClassification
open Set Filter Function MeasureTheory Metric TopologicalSpace Tod4
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

set_option maxHeartbeats 1400000 in
theorem actual_box_original_horizon_smooth
    (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M→ℝ,ContMDiff STModel 𝓘(ℝ) ∞ φ→HasCompactSupport φ→tsupport φ⊆V→
      H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ=0) :
    ∃ r>0,ContDiffOn ℝ ∞ D.b (ball (0:SpaceModel) r) := by
  let G := nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
  let A := fun (i j : Ix3) (Z : SpaceModel×ℝ)=>horizonPhysicalGraphA G Z.1 i Z.2 j
  let C := fun (i : Ix3) (Z : SpaceModel×ℝ)=>horizonPhysicalGraphC G Z.1 i Z.2
  obtain ⟨O,o,k,_,kO,rA,rA₀,J,a,c,sym,_⟩ := D.actual_box_original_lower_graph_raw_C2_coefficients
  obtain ⟨rE,rE₀,ell,he,E⟩ := D.actual_box_uniform_appendix_symbol
  obtain ⟨rW,rW₀,W⟩ := D.actual_box_original_affine_rows_weak hZero
  obtain ⟨rV,rV₀,_,V⟩ := D.actual_box_material_H2_data hZero
  have u₁ := V.contDiffOn
  let e := rE/((D.C:ℝ)+1)
  have dp : 0<(D.C:ℝ)+1 := by positivity
  have e₀ : 0<e := div_pos rE₀ dp
  let R := min rA (min rW (min (rV) e))
  have R₀ : 0<R := lt_min rA₀ (lt_min rW₀ (lt_min rV₀ e₀))
  have RA : R≤rA := min_le_left _ _
  have RW : R≤rW := (min_le_right _ _).trans (min_le_left _ _)
  have RV : R≤rV := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have RE : R≤e := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let Ω := actualGraphAffineBall (0:SpaceModel) R
  have ex : e≤rE := div_le_self rE₀.le (le_add_of_nonneg_left D.C.coe_nonneg)
  have eb : (D.C:ℝ)*e≤rE := by
    unfold e
    rw [←mul_div_assoc,div_le_iff₀ dp]
    linarith only [rE₀]
  have JE (x : SpaceModel) (hx : x∈Ω) : (x,D.b x)∈closedBall (0:SpaceModel×ℝ) rE := by
    have xR : ‖x‖≤R := by
      have h : x∈closedBall (0:SpaceModel) R := ball_subset_closedBall hx
      simpa only [mem_closedBall,dist_zero_right] using h
    have s := D.lip.dist_le_mul x 0
    rw [Real.dist_eq,D.center,sub_zero,dist_zero_right] at s
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    exact ⟨xR.trans (RE.trans ex),(s.trans (mul_le_mul_of_nonneg_left (xR.trans RE) D.C.coe_nonneg)).trans eb⟩
  have F (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest Ω φ) :
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow
        (fun x i j=>A i j (x,D.b x)) (fun i x=>C i (x,D.b x)) D.b i y)
        (fun _=>0) φ x)=0 := by
    exact W φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans (ball_subset_ball RW)⟩
  refine ⟨R,R₀,?_⟩
  exact actualGraph_true_original_affine_smooth Ω O o A C D.b (u₁.mono (ball_subset_ball RV))
    (fun x hx=>kO (J (closedBall_subset_closedBall RA (ball_subset_closedBall hx)))) a c
    (fun x _ i j=>sym (x,D.b x) i j) ell he (fun x hx=>E (x,D.b x) (JE x hx)) F

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_box_original_horizon_smooth