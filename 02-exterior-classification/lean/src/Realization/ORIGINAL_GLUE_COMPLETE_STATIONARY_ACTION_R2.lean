import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_SET_R5

/-! Same complete stationary action on the glued model: time
translation in the exterior and in each signed collar reads the
same points of the overlap and never changes a true root tag. -/
namespace EMClassification.ConverseGlue
open Set Function
noncomputable section
set_option autoImplicit false
variable {X I : Type*} {C:I→Type*} [TopologicalSpace X]
  [∀i,TopologicalSpace (C i)]

def gluedStationaryEval (e : ∀i,OpenPartialHomeomorph (C i) X)
    (f:ℝ→X→X) (g:∀i,ℝ→C i→C i) (t:ℝ) : Space e→Space e :=
  Sum.elim (fun x=>exteriorIncl e (f t x)) (fun p=>collarIncl e p.1 (g p.1 t p.2.val))

theorem original_glued_stationary_flow_reads_collar
    (e : ∀i,OpenPartialHomeomorph (C i) X)
    (f:ℝ→X→X) (g:∀i,ℝ→C i→C i)
    (overlap:∀i t c,c∈(e i).source→(e i) (g i t c)=f t ((e i) c))
    (keep:∀i t c,c∈(e i).source→g i t c∈(e i).source)
    (i:I) (t:ℝ) (c:C i) :
    gluedStationaryEval e f g t (collarIncl e i c)=collarIncl e i (g i t c) := by
  by_cases h:c∈(e i).source
  · rw [collarIncl_agrees e i c h,collarIncl_agrees e i (g i t c) (keep i t c h),overlap i t c h]
    rfl
  · conv_lhs => rw [collarIncl_beyond e i c h]
    rfl

theorem original_glued_stationary_flow_has_all_real_times
    (e : ∀i,OpenPartialHomeomorph (C i) X)
    (f:ℝ→X→X) (g:∀i,ℝ→C i→C i)
    (overlap:∀i t c,c∈(e i).source→(e i) (g i t c)=f t ((e i) c))
    (keep:∀i t c,c∈(e i).source→g i t c∈(e i).source)
    (F0:∀x,f 0 x=x) (Fadd:∀s t x,f (s+t) x=f s (f t x))
    (G0:∀i c,g i 0 c=c) (Gadd:∀i s t c,g i (s+t) c=g i s (g i t c)) :
    (∀p,gluedStationaryEval e f g 0 p=p) ∧
    (∀s t p,gluedStationaryEval e f g (s+t) p=
      gluedStationaryEval e f g s (gluedStationaryEval e f g t p)) := by
  have A := original_glued_stationary_flow_reads_collar e f g overlap keep
  constructor
  · rintro (x|⟨i,⟨c,hc⟩⟩)
    · change exteriorIncl e (f 0 x)=exteriorIncl e x
      rw [F0]
    · rw [←collarIncl_beyond e i c hc,A,G0]
  · rintro s t (x|⟨i,⟨c,hc⟩⟩)
    · change exteriorIncl e (f (s+t) x)=exteriorIncl e (f s (f t x))
      rw [Fadd]
    · rw [←collarIncl_beyond e i c hc]
      simp only [A,Gadd]

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_glued_stationary_flow_reads_collar
#print axioms EMClassification.ConverseGlue.original_glued_stationary_flow_has_all_real_times
