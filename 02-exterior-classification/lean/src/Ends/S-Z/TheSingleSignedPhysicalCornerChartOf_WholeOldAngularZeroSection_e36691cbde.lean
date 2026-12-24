import C30RSeatEndsAtEachActuallyRegisteredCornerBothMaterialFieldsAndAllTheirDerivativesAgreeWithTheCompletedArmOnItsWholeClosedPhysicalQuadrantR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M][T2Space M]
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
local notation "𝕍" => (ℝ×(ℝ×(ℝ×ℝ)))

/-- In the overlap of the true origin set with a completed arm, the
four-dimensional signed chart selected at ONE label reads an entire
angular germ of the actual old origin map. The equality comes from the
same positive A-ray at B=0 in the two charts, not from assuming that
either old angle chart inverts the orbit projection. -/
theorem the_same_signed_completion_at_one_attained_label_reads_every_nearby_physical_zero_of_the_very_same_material_arm_on_its_angular_zero_section
    (J:ℝ→ℝ×C→M)(κ:ℝ)(U:Set C)(q:U→M)
    (each:∀u:U,ActualPhysicalOverlapOfTheSameCompletedWedge J κ u.val (q u))
    (y:U)(j:𝕍→M)(own:ActualPhysicalOverlapWrittenBy J κ y.val (q y) j):
    let c:=chartAt (ℝ×ℝ) y.val
    ∀ᶠ u:U in 𝓝 y,j (0,0,c u.val)=q u:=by
  classical
  intro c
  obtain ⟨_,⟨O,op,pin,reg,agree⟩,_⟩:=own
  have cy:y.val∈c.source:=mem_chart_source _ _
  have embed:ContinuousAt (fun u:U=>((0,0,c u.val):𝕍)) y:=
    continuousAt_const.prodMk (continuousAt_const.prodMk ((c.continuousAt cy).comp continuous_subtype_val.continuousAt))
  have hin:∀ᶠ u:U in 𝓝 y,((0:ℝ),0,c u.val)∈O:=embed.preimage_mem_nhds (op.mem_nhds pin)
  have hchart:∀ᶠ u:U in 𝓝 y,u.val∈c.source:=continuous_subtype_val.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds cy)
  filter_upwards [hin,hchart] with u hu cu
  obtain ⟨j₁,atU,⟨O₁,oo,o₁,rr,gg⟩,_⟩:=each u
  let d:=chartAt (ℝ×ℝ) u.val
  let a:ℝ→𝕍:=fun t=>(0,t,c u.val)
  let a₁:ℝ→𝕍:=fun t=>(0,t,d u.val)
  have ca:Continuous a:=continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have cb:Continuous a₁:=continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have ia:a 0∈O:=hu
  have ib:a₁ 0∈O₁:=o₁
  have leftEnd:Tendsto (j∘a) (𝓝[>] (0:ℝ)) (𝓝 (j (a 0))):=
    (((reg _ ia).2.continuousAt.comp ca.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have rightEnd:Tendsto (j₁∘a₁) (𝓝[>] (0:ℝ)) (𝓝 (j₁ (a₁ 0))):=
    (((rr _ ib).2.continuousAt.comp cb.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have order:(Ioi (0:ℝ))∈𝓝[>] (0:ℝ):=self_mem_nhdsWithin
  have ha:a ⁻¹' O∈𝓝[>] (0:ℝ):=mem_nhdsWithin_of_mem_nhds (ca.continuousAt.preimage_mem_nhds (op.mem_nhds ia))
  have hb:a₁ ⁻¹' O₁∈𝓝[>] (0:ℝ):=mem_nhdsWithin_of_mem_nhds (cb.continuousAt.preimage_mem_nhds (oo.mem_nhds ib))
  have eq:(j∘a)=ᶠ[𝓝[>] (0:ℝ)]j₁∘a₁:=by
    filter_upwards [order,ha,hb] with t ht h₀ h₁
    have h0:j (a t)=J (κ*t*0/2) (Real.log t/κ,u.val):=by
      have h:=agree (a t) h₀ ht
      change j (a t)=J (κ*t*0/2) (Real.log t/κ,c.symm (c u.val)) at h
      rw [c.left_inv cu] at h;exact h
    have h1:j₁ (a₁ t)=J (κ*t*0/2) (Real.log t/κ,u.val):=by
      have h:=gg (a₁ t) h₁ ht
      change j₁ (a₁ t)=J (κ*t*0/2) (Real.log t/κ,d.symm (d u.val)) at h
      rw [d.left_inv (mem_chart_source _ _)] at h;exact h
    exact h0.trans h1.symm
  exact (tendsto_nhds_unique_of_eventuallyEq leftEnd rightEnd eq).trans atU
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_signed_completion_at_one_attained_label_reads_every_nearby_physical_zero_of_the_very_same_material_arm_on_its_angular_zero_section
