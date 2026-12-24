import C30RTod5EverySignedTerminalCoordinateReadsItsOriginalOrbitsLiteralLogarithmAndAngleOnBothPhysicalPages

namespace EMClassification.Tod4
open Set Filter Function Topology
noncomputable section
set_option autoImplicit false
variable {Q I:Type*}[TopologicalSpace Q]{Y J:I→Type*}[∀i,TopologicalSpace (Y i)]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

theorem c30rTod5_the_actual_inner_terminal_target_reads_only_the_same_original_receiving_angles
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)
    (p:I→OpenPartialHomeomorph ℝ ℝ)(θ:∀i,J i→OpenPartialHomeomorph (Y i) E)
    (d:c30rTod5SameOriginalCut e c→ℝ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts d Q (Σ i,J i) E)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→
      ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (j:Σi,J i):
    Prod.snd '' (A.terminal j).target⊆(θ j.1 j.2).target:=by
  rintro β ⟨z,zt,rfl⟩
  let q: c30rTod5SameOriginalCut e c:=(A.terminal j).symm z
  have qs:q∈(A.terminal j).source:=(A.terminal j).map_target zt
  have φ:q.val∈(c30rTod5PhysicalRimChart e p θ j).source:=
    show q∈Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source from dom j ▸ qs
  have qy:((e j.1) q.val).2∈(θ j.1 j.2).source:=φ.2.2
  have Θ:(θ j.1 j.2) ((e j.1) q.val).2=z.2:=by
    have a:=congrArg Prod.snd (read j q qs)
    change (A.terminal j q).2=(θ j.1 j.2) ((e j.1) q.val).2 at a
    rw [show A.terminal j q=z from (A.terminal j).right_inv zt] at a
    exact a.symm
  exact Θ ▸ (θ j.1 j.2).map_source qy

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_inner_terminal_target_reads_only_the_same_original_receiving_angles
