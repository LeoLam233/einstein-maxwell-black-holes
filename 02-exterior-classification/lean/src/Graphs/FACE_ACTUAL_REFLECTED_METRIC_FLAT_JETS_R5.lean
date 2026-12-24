import TOD4_GRAPH_FACE_ACTUAL_BOOST_TAYLOR_PARITY_R4

/-! The reflection defect of the original written metric has every
actual coordinate jet zero at the same fixed normal section.
This is an equality of derivatives of the real metric, not a
formal Taylor series postulate. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualFace_axisWord_sub_same_chart
    (axis : ι→E) (I : List ι) (f g : E→ℝ) (O : Opens E)
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    EqOn (actualFaceAxisWord axis I (fun x=>f x-g x))
      (fun x=>actualFaceAxisWord axis I f x-actualFaceAxisWord axis I g x) O := by
  induction I with
  | nil =>
    intro x _
    rfl
  | cons i I ih =>
    intro x hx
    have e : actualFaceAxisWord axis I (fun y=>f y-g y)=ᶠ[𝓝 x]
        (fun y=>actualFaceAxisWord axis I f y-actualFaceAxisWord axis I g y) :=
      (O.isOpen.eventually_mem hx).mono (fun _ hy=>ih hy)
    have F := ((actualFace_actualAxisWord_is_smooth axis I O f hf).contDiffAt
      (O.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have G := ((actualFace_actualAxisWord_is_smooth axis I O g hg).contDiffAt
      (O.isOpen.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (actualFaceAxisWord axis I (fun y=>f y-g y)) x (axis i)=_
    rw [e.fderiv_eq]
    have d := (F.hasFDerivAt.sub G.hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>actualFaceAxisWord axis I f y-actualFaceAxisWord axis I g y) x=_ at d
    rw [d,_root_.sub_apply]
    rfl

theorem actualFace_same_metric_reflection_defect_flat
    (axis : Ix4→SpaceTimeModel) (scale : ℝ) (hscale : 1<scale)
    (A J : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (a : ∀ i,A (axis i)=actualFaceBoostScalar scale i • axis i)
    (j : ∀ i,J (axis i)=actualGraphFaceMetricSign i • axis i)
    (O : Opens SpaceTimeModel) (p : SpaceTimeModel) (pO : p∈O)
    (Ap : A p=p) (Jp : J p=p) (JO : MapsTo J O O)
    (G : Cov2) (hG : ∀ i k,ContDiffOn ℝ ∞ (fun x=>G x i k) O)
    (inv : ∀ i k,(fun x=>G x i k)=ᶠ[𝓝 p]
      (fun x=>actualFaceBoostScalar scale i*actualFaceBoostScalar scale k*G (A x) i k)) :
    ∀ i k (I : List Ix4),
      actualFaceAxisWord axis I (fun x=>G x i k-actualGraphFaceMetricSign i*actualGraphFaceMetricSign k*G (J x) i k) p=0 := by
  intro i k I
  have T : ContDiffOn ℝ ∞ (fun x=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign k*G (J x) i k) O :=
    contDiffOn_const.mul ((hG i k).comp J.contDiff.contDiffOn JO)
  have E := actualFace_same_metric_boost_produces_reflection_Taylor axis scale hscale A J a j O p pO Ap Jp G hG inv
  rw [actualFace_axisWord_sub_same_chart axis I _ _ O (hG i k) T pO]
  exact sub_eq_zero.mpr (E i k I)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_axisWord_sub_same_chart
#print axioms EMClassification.Tod4.actualFace_same_metric_reflection_defect_flat
