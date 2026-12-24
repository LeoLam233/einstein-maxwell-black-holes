import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_PARAMETER_COLUMNS_R2
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
/-- Translate only original generator time. The full four-component
Jacobian is unchanged, not merely its norm or its time column. -/
theorem horizon_actual_original_time_rebase_of_one_whole_physical_tube_germ_preserves_written_source_and_jacobian
    {M Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F G:OriginalGeneratorTubeParameters→M) (e:M→Y) (V:Set M) (s r:ℝ) (b:ℝ×ℝ)
    (hG:∀ᶠ u in 𝓝 (0:ℝ),∀ (h:ℝ) (a:ℝ×ℝ),F (h,(a,s+u))=G (h,(a,u))) :
    let q:OriginalGeneratorTubeParameters:=(r,(b,0))
    let z:OriginalGeneratorTubeParameters:=(r,(b,s))
    (∀ᶠ v in 𝓝 q,G v∈V) → ContDiffAt ℝ (1+1) (e ∘ G) q →
    (∀ᶠ v in 𝓝 z,F v∈V) ∧ ContDiffAt ℝ (1+1) (e ∘ F) z ∧ fderiv ℝ (e ∘ F) z=fderiv ℝ (e ∘ G) q := by
  dsimp only
  intro hSrc hC
  let q:OriginalGeneratorTubeParameters:=(r,(b,0))
  let z:OriginalGeneratorTubeParameters:=(r,(b,s))
  let d:OriginalGeneratorTubeParameters:=(0,(0,s))
  let R:=fun v:OriginalGeneratorTubeParameters => v-d
  have hR:R z=q:=by
    change (r-0,(b-0,s-s))=(r,(b,0))
    simp
  have hCR:ContDiffAt ℝ (1+1) R z:=(contDiff_id.sub contDiff_const).contDiffAt
  have hDR:HasFDerivAt R (ContinuousLinearMap.id ℝ OriginalGeneratorTubeParameters) z:=(hasFDerivAt_id z).sub_const d
  have hT:Tendsto (fun v:OriginalGeneratorTubeParameters => v.2.2-s) (𝓝 z) (𝓝 0):=by
    have h : ContinuousAt (fun v:OriginalGeneratorTubeParameters => v.2.2-s) z:= (continuous_snd.snd.sub continuous_const).continuousAt
    simpa only [z,sub_self] using h.tendsto
  have hEq:∀ᶠ v in 𝓝 z,F v=G (R v):=by
    filter_upwards [hT.eventually hG] with v hv
    have hh:s+(v.2.2-s)=v.2.2:=by abel
    have h:= hv v.1 v.2.1
    change F v=G (v.1-0,(v.2.1-0,v.2.2-s))
    simpa only [hh,sub_zero,Prod.mk.eta] using h
  have hSC:ContDiffAt ℝ (1+1) (e ∘ G) (R z):=hR.symm ▸ hC
  have hD:HasFDerivAt (e ∘ G) (fderiv ℝ (e ∘ G) q) (R z):=hR.symm ▸ (hC.differentiableAt (by norm_num)).hasFDerivAt
  have hN₀:∀ᶠ y in 𝓝 (R z),G y∈V:=by rw [hR]; exact hSrc
  have hN:∀ᶠ v in 𝓝 z,G (R v)∈V:=hCR.continuousAt.tendsto.eventually hN₀
  have hEq':(e ∘ F)=ᶠ[𝓝 z] (e ∘ G) ∘ R:=hEq.mono (fun _ h => congrArg e h)
  refine ⟨?_,(hSC.comp z hCR).congr_of_eventuallyEq hEq',?_⟩
  · filter_upwards [hN,hEq] with v hv h
    exact h ▸ hv
  · have h:=((hD.comp z hDR).congr_of_eventuallyEq hEq').fderiv
    simpa only [ContinuousLinearMap.comp_id] using h
end
end EMClassification
#print axioms EMClassification.horizon_actual_original_time_rebase_of_one_whole_physical_tube_germ_preserves_written_source_and_jacobian
