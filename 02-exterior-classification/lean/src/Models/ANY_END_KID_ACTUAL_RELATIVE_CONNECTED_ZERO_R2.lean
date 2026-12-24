import TOD2_ANY_END_KID_ACTUAL_RELATIVE_LOCAL_ZERO_R2
import Mathlib.Topology.Connected.Clopen

/-! On the true connected spatial tail any one nonzero value rules
out all zeros once the derivative bound is relative. -/
namespace EMClassification
open Set Filter Function Metric Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actual_relative_KID_nowhere_zero_from_one_nonzero_on_same_connected_end
    (W:E→F) (O:Set E) (Open:IsOpen O) (Conn:IsPreconnected O)
    (d:∀x∈O,DifferentiableAt ℝ W x) (c:ℝ)
    (bound:∀x∈O,‖fderiv ℝ W x‖≤c*‖W x‖)
    (nonzero:∃x∈O,W x≠0) :
    ∀x∈O,W x≠0 := by
  let Z : Set E := {x|x∈O∧W x=0}
  have Zo : IsOpen Z := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨δ,dp,room⟩:=Metric.isOpen_iff.mp Open x hx.1
    refine ⟨δ,dp,fun y hy=>⟨room hy,?_⟩⟩
    exact actual_relative_KID_zero_propagates_inside_same_ball W x y δ c hy hx.2
      (fun z hz=>⟨d z (room hz),bound z (room hz)⟩)
  let _ : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp Conn
  let z : Set O := {x|W x.val=0}
  have Zo' : IsOpen z := by
    have H : z= Subtype.val ⁻¹' Z := by
      ext x
      exact ⟨fun e=>⟨x.property,e⟩,fun e=>e.2⟩
    rw [H]
    exact Zo.preimage continuous_subtype_val
  have Wc : Continuous (fun x:O=>W x.val) :=
    continuousOn_iff_continuous_domRestrict.mp
      (fun x h=>(d x h).continuousAt.continuousWithinAt)
  have Zc : IsClosed z := isClosed_eq Wc continuous_const
  intro x hx X
  have full:z=univ := (show IsClopen z from ⟨Zc,Zo'⟩).eq_univ ⟨⟨x,hx⟩,X⟩
  obtain ⟨y,hy,Y⟩:=nonzero
  have ZY : (⟨y,hy⟩:O)∈z := full.symm ▸ mem_univ _
  exact Y ZY

end
end EMClassification
#print axioms EMClassification.actual_relative_KID_nowhere_zero_from_one_nonzero_on_same_connected_end
