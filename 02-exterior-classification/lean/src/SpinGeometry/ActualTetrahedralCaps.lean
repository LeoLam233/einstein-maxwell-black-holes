import C30RSeatSpin.SolidCap
import integration_tod3.RecoveryActualOuterChordEstimate
import integration_tod3.SpinActualTheExplicitOctahedralMarkingIsAHomeomorphismOfTheOriginalPhysicalUnitAngularSphere
import integration_tod3.SpinActualFillingTheActualDisjointEndCollarsAddsOnlyTheirOwnMarkedCentersAndLeavesTheOriginalOrbitOpen

/-! Explicit relative triangulation on each literal 3-dimensional end cap.
There is NO initial complex, triangulation map, spin atlas or cycle as a hypothesis:
the eight tetrahedra are indexed by the signs of the three original axes. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Tod4 Topology
open scoped Topology BigOperators
noncomputable section

def octFace (σ:Ix3→Bool) : Finset ActualSpinOctaVertex :=
  Finset.univ.image (fun j:Ix3=>(j,σ j))

def octTetra (σ:Ix3→Bool) : Finset (Option ActualSpinOctaVertex) := coneFace (octFace σ)

theorem oct_face_mem (σ:Ix3→Bool) (j:Ix3) (b:Bool):
    (j,b)∈octFace σ ↔ σ j=b := by simp [octFace]

theorem oct_face_actual (σ:Ix3→Bool) : octFace σ∈actualSpinOctahedralComplex := by
  intro i both
  have f:σ i=false := (oct_face_mem σ i false).1 both.1
  have t:σ i=true := (oct_face_mem σ i true).1 both.2
  simp [f] at t

theorem oct_tetra_size (σ:Ix3→Bool) : (octTetra σ).card=4 := by
  have inj:Injective (fun j:Ix3=>(j,σ j)) := fun x y eq=>congrArg Prod.fst eq
  have h:(octFace σ).card=3 := by
    unfold octFace
    rw [Finset.card_image_of_injective _ inj]
    decide
  unfold octTetra coneFace
  rw [Finset.card_insert_of_notMem (by simp),Finset.card_image_of_injective _ (Option.some_injective _),h]

theorem octa_solid_faces_are_exactly_the_subfaces_of_eight_tetrahedra (t:Finset (Option ActualSpinOctaVertex)) :
    t∈coneCells actualSpinOctahedralComplex ↔ ∃σ:Ix3→Bool,t⊆octTetra σ := by
  constructor
  · rintro ⟨s,hs,included⟩
    let σ:=fun i:Ix3=>if some (i,false)∈t then false else true
    refine ⟨σ,?_⟩
    intro z hz
    cases z with
    | none =>exact Finset.mem_insert_self _ _
    | some j =>
      rcases j with ⟨i,b⟩
      apply (coneFace_some _ _).2
      apply (oct_face_mem _ _ _).2
      cases b with
      | false => simp [σ,hz]
      | true =>
        have no : some (i,false)∉t := fun no=>hs i
          ⟨(coneFace_some s _).1 (included no),(coneFace_some s _).1 (included hz)⟩
        simp [σ,no]
  · rintro ⟨σ,ht⟩
    exact ⟨octFace σ,oct_face_actual σ,ht⟩

theorem oct_tetra_unique : Injective octTetra := by
  intro σ τ eq
  funext i
  have ins : some (i,σ i)∈octTetra σ := (coneFace_some _ _).2 ((oct_face_mem _ _ _).2 rfl)
  rw [eq] at ins
  exact ((oct_face_mem _ _ _).1 ((coneFace_some _ _).1 ins)).symm

theorem eight_actual_tetrahedra : (Finset.univ.image octTetra).card=8 := by
  rw [Finset.card_image_of_injective _ oct_tetra_unique]
  decide

variable {M I:Type*} [TopologicalSpace M]

/-- The boundary marker at every original angle is literally the six native
signed-axis coefficients of that angle. Its apex maps to the added end with
the prescribed label, not a point identifiable only up to a bijection. -/
theorem eight_tetrahedra_triangulate_each_actual_filled_cap
    (D:ActualSpinOriginalEndFilling M I SpaceModel) (i:I) :
    let h:=actualSpinTheOctahedronHomeomorphismOfTheSamePhysicalAngularSphere
    let L:=coneCells actualSpinOctahedralComplex
    ∃f : actualSpinBarycentricUnderlying L → D.Carrier, Topology.IsEmbedding f ∧
      Set.range f = D.cap i '' closedBall D.point 1 ∧
      (∃o:actualSpinBarycentricUnderlying L, o.val none=1 ∧ (∀j,o.val (some j)=0) ∧ f o=D.added i) ∧
      ∀v:Angle,∃w:actualSpinBarycentricUnderlying L, w.val none=0 ∧
        (∀j,w.val (some j)=(h v).val j) ∧ f w=D.cap i (D.point+v.val) := by
  intro h L
  let n : Angle := ⟨endUnitAxis 0,by simpa only [Metric.mem_sphere,dist_zero_right] using Recovery.actual_recovery_end_axis_norm 0⟩
  let T:=solidHomeomorph h n
  let f:=fun w:actualSpinBarycentricUnderlying L=>D.cap i (D.point+(T.symm w).val)
  have emb : Topology.IsEmbedding f := (D.cap_openEmbedding i).isEmbedding.comp
    ((Homeomorph.addLeft D.point).isEmbedding.comp (((Metric.isClosed_closedBall : IsClosed (closedBall (0:SpaceModel) 1)).isClosedEmbedding_subtypeVal.isEmbedding).comp T.symm.isEmbedding))
  refine ⟨f,emb,?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨w,rfl⟩
      refine ⟨D.point+(T.symm w).val,?_,rfl⟩
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      simpa only [Metric.mem_closedBall,dist_zero_right] using (T.symm w).property
    · rintro ⟨z,hz,rfl⟩
      let a:CapBall:=⟨z-D.point,by simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hz⟩
      refine ⟨T a,?_⟩
      change D.cap i (D.point+(T.symm (T a)).val)=D.cap i z
      rw [T.symm_apply_apply]
      change D.cap i (D.point+(z-D.point))=D.cap i z
      congr 1
      abel
  · let o:CapBall:=⟨0,by simp⟩
    have v := (solid_apex_and_entire_boundary h n).1
    refine ⟨T o,v.1,v.2,?_⟩
    change D.cap i (D.point+(T.symm (T o)).val)=D.added i
    rw [T.symm_apply_apply]
    change D.cap i (D.point+0)=D.added i
    rw [add_zero,D.cap_center]
  · intro v
    let a:CapBall:=⟨v.val,by simp [Metric.mem_closedBall,dist_zero_right,angle_unit]⟩
    have hv := (solid_apex_and_entire_boundary h n).2 v
    refine ⟨T a,hv.1,hv.2,?_⟩
    change D.cap i (D.point+(T.symm (T a)).val)=D.cap i (D.point+v.val)
    rw [T.symm_apply_apply]

#print axioms octa_solid_faces_are_exactly_the_subfaces_of_eight_tetrahedra
#print axioms eight_actual_tetrahedra
#print axioms eight_tetrahedra_triangulate_each_actual_filled_cap
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin