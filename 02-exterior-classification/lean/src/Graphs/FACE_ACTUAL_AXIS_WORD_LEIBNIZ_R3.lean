import TOD4_GRAPH_FACE_ACTUAL_DIAGONAL_AXIS_JETS_R2

/-! Every derivative of the genuine angular-switch product is a finite
Leibniz sum of true derivatives. The split includes multiplicity,
so there is no assumption that the normal derivatives commute. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualFaceLeibnizSplits : List ι→List (List ι×List ι)
  | []=>[([],[])]
  | i::I=>(actualFaceLeibnizSplits I).map (fun p=>(i::p.1,p.2)) ++
    (actualFaceLeibnizSplits I).map (fun p=>(p.1,i::p.2))

private def faceWordsTimes (axis : ι→E) (f g : E→ℝ) (p : List ι×List ι) (x : E) : ℝ :=
  actualFaceAxisWord axis p.1 f x*actualFaceAxisWord axis p.2 g x

private def faceWordsTimesDerivative
    (axis : ι→E) (f g : E→ℝ) (p : List ι×List ι) (x : E) : E→L[ℝ]ℝ :=
  actualFaceAxisWord axis p.1 f x • fderiv ℝ (actualFaceAxisWord axis p.2 g) x+
    actualFaceAxisWord axis p.2 g x • fderiv ℝ (actualFaceAxisWord axis p.1 f) x

private theorem faceWordProducts_sum_deriv (axis : ι→E) (f g : E→ℝ)
    (O : Opens E) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (x : E) (hx : x∈O) (P : List (List ι×List ι)) :
    HasFDerivAt (fun y=>(P.map (fun p=>faceWordsTimes axis f g p y)).sum)
       ((P.map (fun p=>faceWordsTimesDerivative axis f g p x)).sum) x := by
  induction P with
  | nil => simpa only [List.map_nil,List.sum_nil] using hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x
  | cons p P ih =>
    have hf' := ((actualFace_actualAxisWord_is_smooth axis p.1 O f hf).contDiffAt
      (O.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hg' := ((actualFace_actualAxisWord_is_smooth axis p.2 O g hg).contDiffAt
      (O.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have T : HasFDerivAt (faceWordsTimes axis f g p) (faceWordsTimesDerivative axis f g p x) x :=
      hf'.hasFDerivAt.mul hg'.hasFDerivAt
    simp only [List.map_cons,List.sum_cons]
    exact (T.add ih).congr_of_eventuallyEq (Eventually.of_forall (fun _=>rfl))

private theorem faceWordProducts_sum_reads_axis (axis : ι→E) (f g : E→ℝ)
    (x : E) (i : ι) (P : List (List ι×List ι)) :
    ((P.map (fun p=>faceWordsTimesDerivative axis f g p x)).sum) (axis i)=
      ((P.map (fun p=>faceWordsTimes axis f g (i::p.1,p.2) x)).sum)+
      ((P.map (fun p=>faceWordsTimes axis f g (p.1,i::p.2) x)).sum) := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons,List.sum_cons,_root_.add_apply,ih]
    simp only [faceWordsTimesDerivative,faceWordsTimes,actualFaceAxisWord,
      _root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring

theorem actualFace_axisWord_true_Leibniz
    (axis : ι→E) (f g : E→ℝ) (I : List ι) (O : Opens E)
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    EqOn (actualFaceAxisWord axis I (fun x=>f x*g x))
      (fun x=>(actualFaceLeibnizSplits I).map
        (fun p=>actualFaceAxisWord axis p.1 f x*actualFaceAxisWord axis p.2 g x) |>.sum) O := by
  induction I with
  | nil =>
    intro x _
    simp [actualFaceAxisWord,actualFaceLeibnizSplits]
  | cons i I ih =>
    intro x hx
    have e : actualFaceAxisWord axis I (fun x=>f x*g x)=ᶠ[𝓝 x]
        (fun y=>((actualFaceLeibnizSplits I).map (fun p=>faceWordsTimes axis f g p y)).sum) :=
      (O.isOpen.eventually_mem hx).mono (fun _ hy=>ih hy)
    have Q := faceWordProducts_sum_deriv axis f g O hf hg x hx (actualFaceLeibnizSplits I)
    change (fderiv ℝ (actualFaceAxisWord axis I (fun x=>f x*g x)) x) (axis i)=_
    rw [e.fderiv_eq,Q.fderiv,faceWordProducts_sum_reads_axis]
    simp only [actualFaceLeibnizSplits,List.map_append,List.map_map,List.sum_append,faceWordsTimes]
    rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_axisWord_true_Leibniz
