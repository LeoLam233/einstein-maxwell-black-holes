import TOD6_OTHER_END_ACTUAL_TRUE_MARKED_PREFIX_AND_ITS_ORIGINAL_BOUNDED_TIME_RADIAL_SLAB
import TOD6_OTHER_END_ACTUAL_ORIGINAL_MARKED_UNIT_ARC_CONDITION_PRESERVED_BY_GERMS_AND_SIGNED_CLOCKS_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Choose the outward parameter at one point of the true bilateral
curve. Both signs are allowed at a tangency; no away-from-tangency
assumption is used. -/
theorem other_end_actual_one_true_bilateral_chart_starts_a_positive_outward_matched_prefix
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x₀ : Q.raw.outside} {s A : ℝ}
    (c : ℝ→SpaceModel) (l : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (hArc : ∀ᶠ t in 𝓝 0, OtherEndOriginalSmallMarkedArcAt Q x₀ s A c l t) :
    ∃ b>0, ∃ k, OtherEndMarkedCornerPrefix Q x₀ s A (c 0) (l 0) b k := by
  let r := fun t => ‖c t‖^2
  have hc := hArc.self_of_nhds.1
  have hCoord (i : Ix3) : ContDiffAt ℝ 2 (fun a => c a i) 0 :=
    (show SpaceModel →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.contDiffAt.comp 0 hc
  have hSq : ContDiffAt ℝ 2 (fun a => ∑ i : Ix3,(c a i)^2) 0 :=
    ContDiffAt.sum (fun i _ => (hCoord i).pow 2)
  have hR : ContDiffAt ℝ 2 r 0 :=
    hSq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => EuclideanSpace.real_norm_sq_eq (c z))
  let σ : ℝ := if 0≤deriv r 0 then 1 else -1
  have hσ : σ=1 ∨ σ= -1 := by dsimp [σ]; split <;> simp_all
  have hPos : 0≤deriv r 0 * σ := by
    dsimp [σ]
    split_ifs with hh
    · simpa using hh
    · have h := (not_le.mp hh).le
      simpa using h
  let F : ℝ→ℝ := fun z => 0+σ*(z-0)
  have hF0 : F 0=0 := by simp [F]
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hD : HasDerivAt F σ 0 := by simpa [F] using (hasDerivAt_id (0:ℝ)).const_mul σ
  have hU : ∀ᶠ t in 𝓝 0, OtherEndOriginalSmallMarkedArcAt Q x₀ s A (c ∘ F) (l ∘ F) t := by
    have hT : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [hF0] using (hF.continuousAt (x:=0)).tendsto
    exact (hT.eventually hArc).mono (fun t h => OtherEndOriginalSmallMarkedArcAt.signed_clock_shift c l 0 0 σ t hσ h)
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hU
  let b := ε/2
  have hb : 0<b := half_pos hε
  refine ⟨b,hb,l (F b),c ∘ F,l ∘ F,?_,?_,rfl,?_,?_⟩
  · simp [Function.comp_apply,hF0]
  · simp [Function.comp_apply,hF0]
  · have hR' : HasDerivAt r (deriv r 0) (F 0) := hF0.symm ▸ (hR.differentiableAt (by decide)).hasDerivAt
    have hEq := (hR'.comp 0 hD).deriv
    exact hEq.symm ▸ hPos
  · intro t ht
    apply hB
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hε)

end
end EMClassification
#print axioms EMClassification.other_end_actual_one_true_bilateral_chart_starts_a_positive_outward_matched_prefix
