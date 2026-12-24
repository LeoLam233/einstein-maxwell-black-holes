import TOD2_NORM_ORIGINAL_FULL_NATIVE_MAXWELL_DECAY_R5
import TOD2_NORM_ACTUAL_NORMALIZED_MAXWELL_AND_TWIST_FIELD_R7
import TOD2_NORM_ACTUAL_NORMAL_FRAME_UNIFORM_SLOT_PRICE_R4

/-! Fixed phase/orientation rescaling preserves the original
Maxwell rate in all slots of the same normalized chart.
There is no extra far-time or plane-height factor. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4820
set_option maxHeartbeats 4600000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V4 M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_normalized_both_native_Maxwell_rates
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a)
    (Q:E→L[ℝ]E) (Qinv:Function.Involutive Q) (Qn:∀x:E,‖Q x‖=‖x‖)
    (δ:ℝ) (dα:δ≤H.selectedEnd.exponent) :
    let L := normNullPhaseNativeSpacetimeLinear a Q
    let J := fluxTransferMatrix L
    let g : Cov2 := fun z=>
      let x := (normOriginalTailFrame.symm z).2
      normOriginalStationaryMetricBlock (H.normActualNormalizedNullLapse a Q x)
         (H.normActualNormalizedNullShift a Q x) (H.normActualNormalizedSpatialMetric Q x)
    let F : Cov2 := fun z=>Jᵀ*(show FourMatrix from H.normRealTailWrittenTensor H.F (L z))*J
    ∃R≥max H.R 1,∃C>0,∀z:V4,R<‖(normOriginalTailFrame.symm z).2‖→
      let r := ‖(normOriginalTailFrame.symm z).2‖
      ∀i j:Ix4,|F z i j|≤C*r^(-1-δ/2:ℝ) ∧
        |writtenFixedHodge g F 1 z i j|≤C*r^(-1-δ/2:ℝ) := by
  intro L J g F
  obtain ⟨R₀,r₀,C,c0,H₀⟩ := H.norm_real_both_native_Maxwell_all_slots_decay
  obtain ⟨R₁,r₁,H₁⟩ := H.norm_actual_original_product_metric_Killing_regular
  have nz := (norm_actual_null_phase_native_time_axis_and_orientation a a0.ne' Q Qinv).2
  let R := max R₀ R₁
  let B := 1+∑i:Ix4,∑j:Ix4,|J i j|
  have B₀ : 0<B := by unfold B;positivity
  have JB (i j:Ix4) : |J i j|≤B := by
    have a : |J i j|≤∑k:Ix4,|J i k| := Finset.single_le_sum (f:=fun k:Ix4=>|J i k|) (fun k _=>abs_nonneg _) (Finset.mem_univ j)
    have b : (∑k:Ix4,|J i k|)≤∑m:Ix4,∑k:Ix4,|J m k| :=
      Finset.single_le_sum (f:=fun m:Ix4=>∑k:Ix4,|J m k|) (fun m _=>Finset.sum_nonneg (fun k _=>abs_nonneg _)) (Finset.mem_univ i)
    exact a.trans (b.trans (by unfold B;linarith))
  refine ⟨R,r₀.trans (le_max_left _ _),16*B^2*C,by positivity,?_⟩
  intro z far r i j
  let g₀ : Cov2 := H.normRealTailWrittenTensor H.g
  let F₀ : Cov2 := H.normRealTailWrittenTensor H.F
  have rr : ‖(normOriginalTailFrame.symm (L z)).2‖=r := by
    rw [norm_NullPhaseNative_ordinary_parts, Qn]
  have hR : H.R<r := ((le_max_left H.R (1:ℝ)).trans (r₀.trans (le_max_left _ _))).trans_lt far
  have A : g z=Jᵀ*g₀ (L z)*J := H.norm_actual_null_phase_same_stationary_metric_matrix a Q z (by rw [Qn];exact hR)
  have gf := (H₁ (L z) (by rw [rr];exact (le_max_right _ _).trans_lt far)).2
  have fcv : F z=Jᵀ*F₀ (L z)*J := rfl
  let s : ℝ := if 0<J.det then 1 else -1
  have ss : s=1∨s= -1 := by by_cases hp:0<J.det <;> simp [s,hp]
  have changeStar : writtenFixedHodge g F 1 z=Jᵀ*writtenFixedHodge g₀ F₀ s (L z)*J := by
    have e := (norm_chart_hodge_signed_actual_matrix_germ (g₀ (L z)) (g z) (F₀ (L z))
      (F z) J gf nz A fcv).2.2
    calc
      _=physicalPointDual (g z) (F z) 1 := writtenFixedHodge_eq_physical g F 1 z
      _=Jᵀ*physicalPointDual (g₀ (L z)) (F₀ (L z)) s*J := e
      _=_ := by rw [writtenFixedHodge_eq_physical g₀ F₀ s]
  have decay := H₀ (L z) (by rw [rr];exact (le_max_left _ _).trans_lt far)
  have r1 : 1≤r := ((le_max_right H.R (1:ℝ)).trans (r₀.trans (le_max_left _ _))).trans far.le
  let W := C*r^(-1-δ/2:ℝ)
  have W0 : 0≤W := by positivity
  have orb : C*r^(-1-H.selectedEnd.exponent/2:ℝ)≤W :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 (by linarith only [dα])) c0.le
  have Fcost (i j:Ix4) : |F₀ (L z) i j|≤W := by
    have p := (decay i j).1
    rw [rr] at p
    exact p.trans orb
  have Bcost (i j:Ix4) : |writtenFixedHodge g₀ F₀ s (L z) i j|≤W := by
    have p := (decay i j).2
    rw [rr] at p
    have eq : |writtenFixedHodge g₀ F₀ s (L z) i j|=
        |writtenFixedHodge g₀ F₀ 1 (L z) i j| := by
      rcases ss with ei|ei
      · rw [ei]
      · rw [ei]; simp [writtenFixedHodge]
    rw [eq]
    exact p.trans orb
  rw [fcv,changeStar]
  constructor
  · exact (norm_stationary_normal_FourMatrix_transform_price (F₀ (L z)) J W B W0 B₀.le Fcost JB i j).trans_eq (by unfold W;ring)
  · exact (norm_stationary_normal_FourMatrix_transform_price (writtenFixedHodge g₀ F₀ s (L z)) J W B W0 B₀.le Bcost JB i j).trans_eq (by unfold W;ring)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_normalized_both_native_Maxwell_rates
