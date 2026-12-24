import TOD4_GRAPH_ACTUAL_FACE_METRIC_VOLUME_INVARIANT_R4

/-! Differentiate a genuine fixed-point diagonal chart pullback in each
actual axis word. The derivative factor includes all argument axes;
it is not inferred from invariance of only the undifferentiated value. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualFaceAxisWord (axis : ι→E) :
    List ι→(E→ℝ)→E→ℝ
  | [],f=>f
  | i::I,f=>fun x=>fderiv ℝ (actualFaceAxisWord axis I f) x (axis i)

theorem actualFace_actualAxisWord_is_smooth (axis : ι→E) (I : List ι)
    (O : Opens E) (f : E→ℝ) (h : ContDiffOn ℝ ∞ f O) :
    ContDiffOn ℝ ∞ (actualFaceAxisWord axis I f) O := by
  induction I with
  | nil => exact h
  | cons i I ih =>
    change ContDiffOn ℝ ∞ (fun x=>fderiv ℝ (actualFaceAxisWord axis I f) x (axis i)) O
    exact (ih.fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const

theorem actualFace_axisWord_germ_congr (axis : ι→E) (I : List ι)
    {f g : E→ℝ} {p : E} (h : f=ᶠ[𝓝 p]g) :
    actualFaceAxisWord axis I f=ᶠ[𝓝 p]actualFaceAxisWord axis I g := by
  induction I with
  | nil => exact h
  | cons i I ih =>
    filter_upwards [ih.eventuallyEq_nhds] with x hx
    change fderiv ℝ (actualFaceAxisWord axis I f) x (axis i)=_
    rw [hx.fderiv_eq]
    rfl

set_option maxHeartbeats 850000 in
theorem actualFace_axisWord_scaling_diagonal
    (axis : ι→E) (I : List ι) (f : E→ℝ) (c : ℝ)
    (A : E→L[ℝ]E) (q : ι→ℝ) (qa : ∀ i,A (axis i)=q i • axis i)
    (O : Opens E) (h : ContDiffOn ℝ ∞ f O) :
    EqOn (actualFaceAxisWord axis I (fun x=>c*f (A x)))
      (fun x=>c*(I.map q).prod*actualFaceAxisWord axis I f (A x)) (A ⁻¹' O) := by
  have U : IsOpen (A ⁻¹' (O : Set E)) := O.isOpen.preimage A.continuous
  induction I with
  | nil =>
    intro x _
    simp [actualFaceAxisWord]
  | cons i I ih =>
    intro x hx
    have e : actualFaceAxisWord axis I (fun x=>c*f (A x))=ᶠ[𝓝 x]
        (fun y=>c*(I.map q).prod*actualFaceAxisWord axis I f (A y)) :=
      (U.eventually_mem hx).mono (fun _ hy=>ih hy)
    have F := (actualFace_actualAxisWord_is_smooth axis I O f h).contDiffAt (O.isOpen.mem_nhds hx)
    have d := ((F.differentiableAt (by simp)).hasFDerivAt.comp x A.hasFDerivAt).const_mul (c*(I.map q).prod)
    simp only [Function.comp_apply] at d
    change (fderiv ℝ (actualFaceAxisWord axis I (fun x=>c*f (A x))) x) (axis i)=_
    rw [e.fderiv_eq,d.fderiv,_root_.smul_apply,ContinuousLinearMap.comp_apply,qa,map_smul,smul_eq_mul]
    change c*(I.map q).prod*(q i*fderiv ℝ (actualFaceAxisWord axis I f) (A x) (axis i))=
      c*(q i*(I.map q).prod)*fderiv ℝ (actualFaceAxisWord axis I f) (A x) (axis i)
    ring

theorem actualFace_axisWord_from_diagonal_germ
    (axis : ι→E) (I : List ι) (f : E→ℝ) (c : ℝ)
    (A : E→L[ℝ]E) (q : ι→ℝ) (qa : ∀ i,A (axis i)=q i • axis i)
    (O : Opens E) (h : ContDiffOn ℝ ∞ f O) (p : E) (hp : p∈O) (Ap : A p=p)
    (sym : f=ᶠ[𝓝 p] (fun x=>c*f (A x))) :
    actualFaceAxisWord axis I f p=c*(I.map q).prod*actualFaceAxisWord axis I f p := by
  have hAp : A p∈O := by rwa [Ap]
  calc
    _ = actualFaceAxisWord axis I (fun x=>c*f (A x)) p :=
      (actualFace_axisWord_germ_congr axis I sym).self_of_nhds
    _ = c*(I.map q).prod*actualFaceAxisWord axis I f (A p) :=
      actualFace_axisWord_scaling_diagonal axis I f c A q qa O h hAp
    _ = _ := by rw [Ap]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_actualAxisWord_is_smooth
#print axioms EMClassification.Tod4.actualFace_axisWord_germ_congr
#print axioms EMClassification.Tod4.actualFace_axisWord_scaling_diagonal
#print axioms EMClassification.Tod4.actualFace_axisWord_from_diagonal_germ
