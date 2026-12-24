import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_PARAMETER_COMPACT_JETS_R4
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_UNIFORM_SMALL_SLOPE_ROOM_R2

open Set Filter Function Matrix Metric
open scoped Topology Matrix ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Uniform physical orbit bounds and a fixed small slope room place
every actual annular pressure datum in one compact positive chamber.
Both g⁻¹ and sqrt det g are read from the very same physical g. -/
theorem actualOuter_same_native_small_annular_data_enters_one_compact_chamber
    (K : ℝ) (K1 : 1≤K) :
    ∃ ε>0,ε≤K ∧
    ∀ (γ : Matrix Ix3 Ix3 ℝ) (l σ : ℝ) (θ p : Ix3→ℝ),
      (∀ i j,|γ⁻¹ i j|≤K) →
      (∀ w : Ix3→ℝ,0≤w ⬝ᵥ (γ⁻¹ *ᵥ w)) →
      |Real.sqrt γ.det|≤K → |l|≤K → |σ|≤K → l^2*σ^2≤K →
      (∀ i,|θ i|≤ε) → (∀ i,|p i|≤ε) →
      actualOuterSameNativePressureData γ l σ θ p ∈
        closedBall (0:ActualOuterAnnularPressureData) K ∩
          {z | (1/2:ℝ)≤1-actualOuterPressureDataNormSquare z} := by
  obtain ⟨δ,δ0,P⟩ := actualOuter_native_scaled_pressure_uniform_small_slope_room K K1
  let ε := min δ K
  have K0 : 0<K := zero_lt_one.trans_le K1
  have ε0 : 0<ε := lt_min δ0 K0
  have εK : ε≤K := min_le_right _ _
  have εδ : ε≤δ := min_le_left _ _
  refine ⟨ε,ε0,εK,fun γ l σ θ p inv pos det al s sg T V=>?_⟩
  have H := P γ l σ θ p inv pos sg
    (fun i=>(T i).trans εδ) (fun i=>(V i).trans εδ)
  let Z := actualOuterSameNativePressureData γ l σ θ p
  have N1 : ‖(fun i j : Ix3=>(γ⁻¹ : Matrix Ix3 Ix3 ℝ) i j)‖≤K := by
    apply (pi_norm_le_iff_of_nonneg K0.le).2
    intro i
    exact (pi_norm_le_iff_of_nonneg K0.le).2 (fun j=>by simpa only [Real.norm_eq_abs] using inv i j)
  have N2 : ‖θ‖≤K := (pi_norm_le_iff_of_nonneg K0.le).2 (fun i=>by
    simpa only [Real.norm_eq_abs] using (T i).trans εK)
  have N3 : ‖p‖≤K := (pi_norm_le_iff_of_nonneg K0.le).2 (fun i=>by
    simpa only [Real.norm_eq_abs] using (V i).trans εK)
  refine ⟨?_,?_⟩
  · change Z∈closedBall _ _
    rw [mem_closedBall,dist_zero_right]
    unfold Z actualOuterSameNativePressureData
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    exact ⟨⟨⟨N1,det⟩,al,s⟩,N2,N3⟩
  · change (1/2:ℝ)≤1-actualOuterPressureDataNormSquare Z
    have E := (actualOuter_parameter_data_reads_exactly_same_native_pressure γ l σ θ p 0).1
    change actualOuterPressureDataNormSquare Z=actualOuterNativePressureNormSquare γ l σ θ p at E
    rw [E]
    exact H.1

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_native_small_annular_data_enters_one_compact_chamber
