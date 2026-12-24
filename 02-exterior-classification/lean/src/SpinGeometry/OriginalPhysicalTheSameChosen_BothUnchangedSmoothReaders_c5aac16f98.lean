import C30RSeatSpin.OriginalPhysicalEveryActualCompactFiniteAngularBodyKeepsItsNativeSmallRoomCoverAndLiteralUnscaledProductCoordinatesR2

/-! Restrict the genuine original angular writer only by its own
small, open receiving target. The resulting convex chart and its
inverse have exactly the original functions, not new angle labels. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Topology TopologicalSpace Metric
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)

theorem c30rTod2_the_chosen_original_angular_reader_restricts_to_its_actual_small_convex_foot_without_changing_either_smooth_direction
    {Y:Type*}[TopologicalSpace Y][ChartedSpace Ω Y]
    (k:OpenPartialHomeomorph Y Ω)(S:Opens Ω)(sub:(S:Set Ω)⊆k.target)(conv:Convex ℝ (S:Set Ω))
    (fw:ContMDiffOn PC PC ∞ k k.source)(bw:ContMDiffOn PC PC ∞ k.symm k.target):
    ∃θ:OpenPartialHomeomorph Y Ω,
      θ.source=k.source∩k ⁻¹' (S:Set Ω) ∧ θ.target=(S:Set Ω) ∧ Convex ℝ θ.target ∧
      (θ:Y→Ω)=k ∧ (θ.symm:Ω→Y)=k.symm ∧
      ContMDiffOn PC PC ∞ θ θ.source ∧ ContMDiffOn PC PC ∞ θ.symm θ.target:=by
  let O:=k.source∩k ⁻¹' (S:Set Ω)
  have oo:IsOpen O:=k.continuousOn.isOpen_inter_preimage k.open_source S.isOpen
  let θ:=k.restr O
  have src:θ.source=O:=(k.restr_source' O oo).trans (inter_eq_right.mpr inter_subset_left)
  have teq:(θ:Y→Ω)=k:=rfl
  have tieq:(θ.symm:Ω→Y)=k.symm:=rfl
  have tar:θ.target=(S:Set Ω):=by
    ext y
    constructor
    · intro yθ
      have y₀:θ.symm y∈O:=src ▸ θ.map_target yθ
      have hit:k (θ.symm y)∈S:=y₀.2
      rw [←teq,θ.right_inv yθ] at hit
      exact hit
    · intro yS
      have yt:y∈k.target:=sub yS
      have h:k.symm y∈O:=⟨k.map_target yt,by change k (k.symm y)∈S; rwa [k.right_inv yt]⟩
      have ys:k.symm y∈θ.source:=src.symm ▸ h
      have hx:=θ.map_source ys
      rw [teq,k.right_inv yt] at hx
      exact hx
  refine ⟨θ,src,tar,tar.symm ▸ conv,teq,tieq,?_,?_⟩
  · rw [teq,src]
    exact fw.mono inter_subset_left
  · rw [tieq,tar]
    exact bw.mono sub

end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinEnd.C30RSeatSpin.c30rTod2_the_chosen_original_angular_reader_restricts_to_its_actual_small_convex_foot_without_changing_either_smooth_direction