import C30RLead14PhysicalFillingHeightR2
import DOC_ACTUAL_FLOWBOX_ORBIT_PROJECTION_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [TopologicalSpace B] [ChartedSpace SpaceModel B]

/-- A total name for the original quotient map into a retained
physical copy. Outside the actual DOC its value is never read. -/
def c30rTod5OriginalRetainedProductPoint
    (H : ClassificationInput (M:=M) (S:=S)) (P : OrbitSpace H.flow H.outside→B)
    (b : B) (x : M) : B := by
  classical
  exact if X : x∈H.outside then P (H.actualOrbitProjection ⟨x,X⟩) else b

@[simp] theorem c30rTod5OriginalRetainedProductPoint_on_original_exterior
    (H : ClassificationInput (M:=M) (S:=S)) (P : OrbitSpace H.flow H.outside→B)
    (b : B) (x : H.actualOutsideOpen) :
    c30rTod5OriginalRetainedProductPoint H P b x.val=P (H.actualOrbitProjection x) := by
  classical
  unfold c30rTod5OriginalRetainedProductPoint
  rw [dite_eq_left (show x.val∈H.outside from x.property)]

/-- One precise read of the old continuous path tube on either of
the literal physical double pages. Smoothness of the two read
coordinates comes from the native manifold quotient and the actual
open inclusion. The geometry assumption is just equality of the
filled tensor with the original physical tensor on this copy, not
any new curve, height bound, or time orientation for a spacelike
Killing field. -/
theorem c30rTod5_the_retained_original_product_inclusion_reads_the_real_timelike_path_tube
    (H : ClassificationInput (M:=M) (S:=S)) :
    let Q := OrbitSpace H.flow H.outside
    let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    ∀ (z : SpaceModel) (zDOC : H.selectedEnd.ι z∈H.outside)
      (a b : ℝ) (L : Set M) (LD : L⊆H.outside) (K : Set H.outside)
      (τ : M→ℝ) (τS : ContMDiffOn STModel RModel ∞ τ H.outside)
      (future : ∀ x∈H.outside,∀ v : TVec x,FutureTimelike H.g H.timeDirection x v→
        0<actualStationaryRealTangent (mfderiv STModel RModel τ x v))
      (P : OpenPartialHomeomorph Q B) (PS : ContMDiffOn CutModel CutModel ∞ P P.source)
      (incl : ∀ x (X : x∈L),H.actualOrbitProjection ⟨x,LD X⟩∈P.source)
      (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (p : B)→ActualFillingWrittenVector p)
      (zero : ∀ x∈K,τ x.val=0),
      let ref := P (H.actualOrbitProjection ⟨H.selectedEnd.ι z,zDOC⟩)
      let q := c30rTod5OriginalRetainedProductPoint H P ref
      (∀ x∈L,∀ v w : TVec x,
        let V := (actualStationaryRealTangent (mfderiv STModel RModel τ x v),mfderiv STModel CutModel q x v)
        let W := (actualStationaryRealTangent (mfderiv STModel RModel τ x w),mfderiv STModel CutModel q x w)
        filledADMShiftPair (A (q x)) (h (q x)) (Z (q x)) 1 V W=H.g x v w) →
      filledADMShiftPair (A ref) (h ref) (Z ref) 1 (1,0) (1,0)<0 →
      ∃ E : C30RLead14RetainedPhysicalCopy H z a b L K A h Z ref,
        E.τ=τ ∧ E.q=q := by
  intro Q qAtlas
  letI : ChartedSpace SpaceModel Q := qAtlas
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro z zD a b L LD K τ τS future P PS incl A h Z zero ref q physical wait
  have T (x : M) (X : x∈L) : ContMDiffAt STModel RModel ∞ τ x :=
    τS.contMDiffAt (H.actualOutside_isOpen.mem_nhds (LD X))
  have Qs (x : M) (X : x∈L) : ContMDiffAt STModel CutModel ∞ q x := by
    let p : H.actualOutsideOpen := ⟨x,LD X⟩
    have pp : H.actualOrbitProjection p∈P.source := incl x X
    have sm : ContMDiffAt STModel CutModel ∞ (P∘H.actualOrbitProjection) p :=
      (PS.contMDiffAt (P.open_source.mem_nhds pp)).comp p H.actualOrbitProjection_smooth.contMDiffAt
    have same : (P∘H.actualOrbitProjection)=(fun r : H.actualOutsideOpen=>q r.val) :=
      funext fun r=>(c30rTod5OriginalRetainedProductPoint_on_original_exterior H P ref r).symm
    rw [same] at sm
    exact (contMDiffAt_subtype_iff (I:=STModel) (I':=CutModel) (U:=H.actualOutsideOpen) (f:=q)).mp sm
  have Far (s : ℝ) : q (H.flow.eval s (H.selectedEnd.ι z))=ref := by
    let p : H.actualOutsideOpen := ⟨H.selectedEnd.ι z,zD⟩
    let ps : H.actualOutsideOpen := ⟨H.flow.eval s p.val,H.outside_stationary s zD⟩
    have label : H.actualOrbitProjection p=H.actualOrbitProjection ps := Quotient.sound ⟨s,rfl⟩
    change c30rTod5OriginalRetainedProductPoint H P ref ps.val=P (H.actualOrbitProjection p)
    exact (c30rTod5OriginalRetainedProductPoint_on_original_exterior H P ref ps).trans (congrArg P label.symm)
  let E : C30RLead14RetainedPhysicalCopy H z a b L K A h Z ref :=
    { τ := τ
      q := q
      τC := fun x X=>(T x X).continuousAt.continuousWithinAt
      qC := fun x X=>(Qs x X).continuousAt.continuousWithinAt
      τD := fun x X=>(T x X).mdifferentiableAt (by simp)
      qD := fun x X=>(Qs x X).mdifferentiableAt (by simp)
      physical := by
        intro x X v V
        exact ⟨future x (LD X) v V,(physical x X v v).symm ▸ V.1⟩
      sameZero := zero
      ref₀ := Far a
      ref₁ := Far b
      wait := wait }
  exact ⟨E,rfl,rfl⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_retained_original_product_inclusion_reads_the_real_timelike_path_tube
