import TOD6_OTHER_END_ACTUAL_NONCOALESCING_CORNER_LIMIT_SKEW_ZERO_R5
import TOD6_OTHER_END_ACTUAL_NATIVE_METRIC_BOTH_LIMITS_R5
import TOD6_OTHER_END_ACTUAL_NATIVE_KID_SKEW_MATRIX_LIMIT_R2
import TOD6_OTHER_END_ACTUAL_ZERO_SKEW_COFINAL_COMPONENT_CAUSAL_LIMIT_R7
import TOD6_OTHER_END_ACTUAL_CAUSAL_LIMIT_CANNOT_ANNIHILATE_TWO_LINES
import TOD6_OTHER_END_ACTUAL_SAME_LOWER_KID_PAIRING_LIMIT
open Set Filter Function
open scoped Topology Manifold Matrix BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

set_option maxHeartbeats 1100000 in
/-- In the same original nonselected site, two limiting normalized
corner normals must coalesce once the actual line and dual eigenvalue
receipts and the original stationary tangency are supplied. -/
theorem other_end_actual_two_true_corner_normal_limits_coalesce_at_same_site
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior) (r : ℝ)
    (hDis : Disjoint (endTail E.ι E.R₀) (endTail H.selectedEnd.ι r))
    (hCof : ∀ t : ℝ, ∃ u : SpaceModel, t < ‖u‖ ∧ E.R₀ < ‖u‖ ∧
      ∃ p ∈ H.cutComponent x₀, p.val = E.ι u)
    (x : ℕ → SpaceModel) (hX : Tendsto (fun n => ‖x n‖) atTop atTop)
    (a b : ℕ → SpaceModel) (u v : SpaceModel) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hA : Tendsto a atTop (𝓝 u)) (hB : Tendsto b atTop (𝓝 v))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (α β γ δ : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 0))
    (hγ : Tendsto γ atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hPhase :
      let Q := H.arbitraryOriginalKIDEnd E
      let k : ℕ → Ix4 → ℝ := fun n => Fin.cases 1 (fun i : Ix3 => a n i)
      let m : ℕ → Ix4 → ℝ := fun n => Fin.cases 1 (fun i : Ix3 => b n i)
      let G := fun n => Q.actualOtherEndNativeFrameMetric (x n)
      let F := fun n => Q.actualOtherEndNativeKillingSkewMatrix (x n)
      let D := fun n => Tod4.physicalPointDual (G n) (F n) s
      (∀ j, ∀ᶠ n in atTop, ∑ i, k n i*F n i j = α n*(∑ i, k n i*G n i j)) ∧
      (∀ j, ∀ᶠ n in atTop, ∑ i, m n i*F n i j = β n*(∑ i, m n i*G n i j)) ∧
      (∀ j, ∀ᶠ n in atTop, ∑ i, k n i*D n i j = γ n*(∑ i, k n i*G n i j)) ∧
      (∀ j, ∀ᶠ n in atTop, ∑ i, m n i*D n i j = δ n*(∑ i, m n i*G n i j)) ∧
      (∀ᶠ n in atTop, ∑ i, Q.normOriginalKIDValueVec (x n) i*k n i = 0) ∧
      (∀ᶠ n in atTop, ∑ i, Q.normOriginalKIDValueVec (x n) i*m n i = 0)) : u = v := by
  let Q := H.arbitraryOriginalKIDEnd E
  let k : ℕ → Ix4 → ℝ := fun n => Fin.cases 1 (fun i : Ix3 => a n i)
  let m : ℕ → Ix4 → ℝ := fun n => Fin.cases 1 (fun i : Ix3 => b n i)
  have hK (i : Ix4) : Tendsto (fun n => k n i) atTop (𝓝 (Fin.cases 1 (fun j : Ix3 => u j) i)) := by
    refine Fin.cases tendsto_const_nhds (fun i' => ?_) i
    exact ((EuclideanSpace.proj i').continuous.tendsto u).comp hA
  have hM (i : Ix4) : Tendsto (fun n => m n i) atTop (𝓝 (Fin.cases 1 (fun j : Ix3 => v j) i)) := by
    refine Fin.cases tendsto_const_nhds (fun i' => ?_) i
    exact ((EuclideanSpace.proj i').continuous.tendsto v).comp hB
  obtain ⟨hαK,hβM,hγK,hδM,hTU,hTV⟩ := hPhase
  by_contra hNe
  obtain ⟨F,hSkew,hF,hZero⟩ := Q.actual_other_end_native_Killing_skew_one_common_matrix
  obtain ⟨hG,hI⟩ := Q.actual_other_end_both_native_metric_limits x hX
  have hF₀ := Tod4.other_end_actual_noncoalescing_true_corner_lines_force_skew_limit_zero atTop
    (fun n => Q.actualOtherEndNativeFrameMetric (x n))
    (fun n => Q.actualOtherEndNativeKillingSkewMatrix (x n)) F s hs k m u v hu hv hNe
    hG hI (hF x hX) hSkew hK hM α β γ δ hα hβ hγ hδ hαK hβM hγK hδM
  obtain ⟨R,C,hC,Tlim,hT,hCausal,hRate⟩ := H.other_end_actual_zero_skew_cofinal_original_component_has_causal_limit
    E x₀ hx₀ r hDis hCof (hZero hF₀)
  have hTlim := other_end_actual_uniform_radial_price_to_tendsto Q.normOriginalKIDValueVec Tlim E.exponent C R
    E.af.1 (fun y hy => hRate y hy.le)
  have hX' : Tendsto x atTop (comap (fun y : SpaceModel => ‖y‖) atTop) := tendsto_comap_iff.mpr hX
  have hRow (i : Ix4) : Tendsto (fun n => Q.normOriginalKIDValueVec (x n) i) atTop (𝓝 (Tlim i)) :=
    ((continuous_apply i).tendsto Tlim).comp (hTlim.comp hX')
  have hU := other_end_actual_lower_KID_zero_pairing_passes_to_same_limit atTop
    (fun n => Q.normOriginalKIDValueVec (x n)) k Tlim u hRow hK hTU
  have hV := other_end_actual_lower_KID_zero_pairing_passes_to_same_limit atTop
    (fun n => Q.normOriginalKIDValueVec (x n)) m Tlim v hRow hM hTV
  exact hNe (other_end_actual_nonzero_causal_native_limit_excludes_two_distinct_normals
    Tlim hT u v hu hv hCausal hU hV)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_two_true_corner_normal_limits_coalesce_at_same_site
