import TOD2_REALIZATION_ACTUAL_GLUE_SAME_BUNDLED_FIELDS_SMOOTH_R5

/-! The same original tensor glued by the true tangent
equivalences retains Lorentz signature on every genuine
model component. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
local notation "E" => SpaceTimeModel

variable {X I:Type*} {C:I→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (C i)]
  [ChartedSpace E X] [∀i,ChartedSpace E (C i)]

theorem original_glued_lorentz_signature_from_same_physical_tangent_equivalences
    (e:∀i,OpenPartialHomeomorph (C i) X) [ChartedSpace E (Space e)]
    (g:MetricField X) (gC:∀i,MetricField (C i)) (G:MetricField (Space e))
    (Jx:X→E≃L[ℝ]E) (Jc:∀i,C i→E≃L[ℝ]E)
    (gx:∀p u v,G (exteriorIncl e p) (Jx p u) (Jx p v)=g p u v)
    (gc:∀i p u v,G (collarIncl e i p) (Jc i p u) (Jc i p v)=gC i p u v)
    (Lx:LorentzSignature g) (Lc:∀i,LorentzSignature (gC i)) :
    LorentzSignature G := by
  intro z
  rcases z with p|⟨i,⟨p,h⟩⟩
  · obtain ⟨A,HA⟩:=Lx p
    let J:=Jx p
    refine ⟨J.symm.trans A,fun u v=>?_⟩
    let U:E:=u
    let V:E:=v
    have Q:=gx p (J.symm U) (J.symm V)
    change G (exteriorIncl e p) (J (J.symm U)) (J (J.symm V))=_ at Q
    rw [J.apply_symm_apply,J.apply_symm_apply] at Q
    exact Q.trans (HA (J.symm U) (J.symm V))
  · obtain ⟨A,HA⟩:=Lc i p
    let J:=Jc i p
    refine ⟨J.symm.trans A,fun u v=>?_⟩
    let U:E:=u
    let V:E:=v
    have Q:=gc i p (J.symm U) (J.symm V)
    change G (collarIncl e i p) (J (J.symm U)) (J (J.symm V))=_ at Q
    rw [J.apply_symm_apply,J.apply_symm_apply] at Q
    have f := congrArg (fun x:Space e=>(show E→L[ℝ]E→L[ℝ]ℝ from G x))
      (collarIncl_beyond e i p h)
    exact (congrArg (fun g:E→L[ℝ]E→L[ℝ]ℝ=>g U V) f).symm.trans (Q.trans (HA (J.symm U) (J.symm V)))

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_glued_lorentz_signature_from_same_physical_tangent_equivalences
