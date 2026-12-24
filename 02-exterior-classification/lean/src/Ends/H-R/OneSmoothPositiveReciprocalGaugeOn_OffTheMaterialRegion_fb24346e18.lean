import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Filter Set Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "𝒜" => 𝓘(ℝ,Ω)
local notation "ℛ" => 𝓘(ℝ,ℝ)
/-- The positive transition carried by the future null normal of one original
Gaussian arm can be removed on a neighborhood of the compact overlap. The two
reciprocal normal factors are both left *exactly* unchanged near any
nonmaterial point, not just asymptotic to their incoming values. -/
theorem a_smooth_positive_transition_of_the_two_physical_null_normals_on_one_original_arm_has_a_single_smooth_positive_reciprocal_correction_agreeing_on_a_whole_neighborhood_of_its_compact_material_seam
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝒜 ∞ C]
    [T2Space C][SecondCountableTopology C](O K:Set C)(oo:IsOpen O)(kc:IsCompact K)(ko:K⊆O)
    (s:C→ℝ)(ss:ContMDiffOn 𝒜 ℛ ∞ s O)(sp:∀x∈O,0<s x):
    ∃(L:Set C)(v:C→ℝ),IsCompact L ∧ L⊆O ∧ ContMDiff 𝒜 ℛ ∞ v ∧ (∀x,0<v x) ∧
      (∀x∈K,∀ᶠ z in 𝓝 x,v z*s z=1 ∧ (v z)⁻¹*(s z)⁻¹=1) ∧
      (∀x∉L,∀ᶠ z in 𝓝 x,v z=1):=by
  classical
  letI :LocallyCompactSpace C:=ChartedSpace.locallyCompactSpace Ω C
  obtain ⟨L,lc,lcl,kl,lo⟩:=exists_compact_closed_between kc oo ko
  obtain ⟨χ,one,off,ran⟩:=exists_contMDiffMap_one_nhds_of_subset_interior 𝒜 (n:=(⊤:ENat)) kc.isClosed kl
  let v:=fun x:C=>(1-χ x)+χ x*(s x)⁻¹
  have far(x:C)(hx:x∉L):∀ᶠ z in 𝓝 x,v z=1:=by
    filter_upwards [lcl.isOpen_compl.mem_nhds hx] with z hz
    simp [v,off z hz]
  refine ⟨L,v,lc,lo,?_,?_,?_,far⟩
  · intro x
    by_cases h:x∈L
    · have ox:=lo h
      have si:ContMDiffAt ℛ ℛ ∞ (fun t:ℝ=>t⁻¹) (s x):=contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.inv (sp x ox).ne')
      have rs:ContMDiffAt 𝒜 ℛ ∞ (fun z:C=>(s z)⁻¹) x:=si.comp x ((ss x ox).contMDiffAt (oo.mem_nhds ox))
      exact ((contMDiffAt_const.sub (χ.contMDiff x)).add ((χ.contMDiff x).mul rs))
    · exact contMDiffAt_const.congr_of_eventuallyEq (far x h)
  · intro x
    by_cases h:x∈L
    · have ci:=ran x
      by_cases z:χ x=0
      · simp [v,z]
      · have cp:0<χ x:=lt_of_le_of_ne ci.1 (Ne.symm z)
        exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ci.2) (mul_pos cp (inv_pos.mpr (sp x (lo h))))
    · rw [(far x h).self_of_nhds];norm_num
  · intro x hx
    filter_upwards [one.filter_mono (nhds_le_nhdsSet hx),oo.mem_nhds (ko hx)] with z cz oz
    have nz: s z≠0:=(sp z oz).ne'
    simp [v,cz,nz]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_smooth_positive_transition_of_the_two_physical_null_normals_on_one_original_arm_has_a_single_smooth_positive_reciprocal_correction_agreeing_on_a_whole_neighborhood_of_its_compact_material_seam
