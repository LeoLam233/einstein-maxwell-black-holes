import C30RSeatSpin.OriginalPhysicalTheActualPositiveFiniteCollarsAdjoinTheirWholeOwnAngularFacesWhileKeepingTheOriginalOrbitOpenR2
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas

/-! The actual regular-radius closed tails keep every old orbit point
separate from the finite physical angular faces attached to that very
orbit. The attached space is not a one-point filling. Its positive
open part and every labelled boundary collar have literal inverses. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace ActualSpinOriginalFiniteFaceAttachment
variable {X I : Type*} {B : I→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (B i)]
  (D : ActualSpinOriginalFiniteFaceAttachment X I B)

theorem secondCountableOfActualOldAndMarkedFiniteWindows [Countable I] [SecondCountableTopology X]
    [∀i,SecondCountableTopology (B i)] : SecondCountableTopology D.Space := by
  let U : Option I→Set D.Space
    | none=>range D.old
    | some i=>range (D.collar i)
  letI : ∀ j,SecondCountableTopology (U j) := fun j=>by
    cases j with
    | none => exact D.old_openEmbedding.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
    | some i => exact (D.collar_openEmbedding i).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U:=U) (fun j=>?_ ) ?_
  · cases j with
    | none => exact D.old_openEmbedding.isOpen_range
    | some i => exact (D.collar_openEmbedding i).isOpen_range
  · apply eq_univ_of_forall
    intro x
    rcases D.whole_actual_carrier_is_covered x with h|⟨i,hi⟩
    · exact mem_iUnion.mpr ⟨none,h⟩
    · exact mem_iUnion.mpr ⟨some i,hi⟩

private theorem push_disjoint_to_actual_boundaries {A Z : Type*} {f : A→Z}
    {P Q : Set A} (i : Injective f) (d : Disjoint P Q) : Disjoint (f '' P) (f '' Q) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eb⟩
  exact (Set.disjoint_left.mp d) ha (i eb ▸ hb)

theorem hausdorffFromSameClosedOldAndFiniteFaceSeparation [T2Space X] [∀i,T2Space (B i)]
    (mixed : ∀ x (z : Σ i,↥(D.face i)),∃ V W : Set D.Space,
      IsOpen V ∧ IsOpen W ∧ D.old x∈V ∧ D.added z∈W ∧ Disjoint V W) :
    T2Space D.Space := by
  constructor
  intro p q ne
  cases p with
  | inl x =>
    cases q with
    | inl y =>
      obtain ⟨u,v,uo,vo,hx,hy,sep⟩ := t2_separation (show x≠y from fun e=>ne (congrArg D.old e))
      exact ⟨D.old '' u,D.old '' v,D.old_openEmbedding.isOpenMap u uo,D.old_openEmbedding.isOpenMap v vo,
        ⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,push_disjoint_to_actual_boundaries D.old_injective sep⟩
    | inr y => exact mixed x y
  | inr x =>
    cases q with
    | inl y =>
      obtain ⟨V,W,Vo,Wo,vy,wx,d⟩ := mixed y x
      exact ⟨W,V,Wo,Vo,wx,vy,d.symm⟩
    | inr y =>
      rcases x with ⟨i,x⟩
      rcases y with ⟨j,y⟩
      by_cases h : i=j
      · subst j
        have e : x.val≠y.val := fun he=>ne (congrArg (fun z : ↥(D.face i)=>D.added ⟨i,z⟩) (Subtype.ext he))
        obtain ⟨u,v,uo,vo,hx,hy,d⟩ := t2_separation e
        exact ⟨D.collar i '' u,D.collar i '' v,(D.collar_openEmbedding i).isOpenMap u uo,
          (D.collar_openEmbedding i).isOpenMap v vo,⟨x.val,hx,D.collar_on_seam i x⟩,
          ⟨y.val,hy,D.collar_on_seam i y⟩,push_disjoint_to_actual_boundaries (D.collar_injective i) d⟩
      · exact ⟨range (D.collar i),range (D.collar j),(D.collar_openEmbedding i).isOpen_range,
          (D.collar_openEmbedding j).isOpen_range,⟨x.val,D.collar_on_seam i x⟩,
          ⟨y.val,D.collar_on_seam j y⟩,D.distinct_collar_ranges h⟩

end ActualSpinOriginalFiniteFaceAttachment

variable {Q I : Type*} {C : I→Type*} [TopologicalSpace Q] [∀ i,TopologicalSpace (C i)]

abbrev OriginalRegularFiniteWindow (C : Type*) (a : ℝ) := C×Ico (0:ℝ) a

def originalRegularFiniteFace (C : Type*) (a : ℝ) : Set (OriginalRegularFiniteWindow C a) :=
  {z | z.2.val=0}

def originalRegularFinitePositiveWindow (C : Type*) [TopologicalSpace C] (a : ℝ) :
    ↥((originalRegularFiniteFace C a)ᶜ : Set (OriginalRegularFiniteWindow C a))≃ₜ C×Ioo (0:ℝ) a where
  toFun z := (z.val.1,⟨z.val.2.val,lt_of_le_of_ne z.val.2.property.1 (Ne.symm z.property),z.val.2.property.2⟩)
  invFun z := ⟨(z.1,⟨z.2.val,z.2.property.1.le,z.2.property.2⟩),z.2.property.1.ne'⟩
  left_inv z := Subtype.ext (Prod.ext rfl rfl)
  right_inv z := Prod.ext rfl rfl
  continuous_toFun := by
    have x : Continuous (fun z : ↥((originalRegularFiniteFace C a)ᶜ : Set (OriginalRegularFiniteWindow C a))=>z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have r : Continuous (fun z : ↥((originalRegularFiniteFace C a)ᶜ : Set (OriginalRegularFiniteWindow C a))=>z.val.2.val) :=
      (continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val
    exact x.prodMk (r.subtype_mk _)
  continuous_invFun :=
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _

def theSameActualRegularFiniteFaceAttachment
    (U : I→TopologicalSpace.Opens Q) (a : I→ℝ)
    (charts : ∀i,U i≃ₜ C i×Ioo (0:ℝ) (a i))
    (separated : Pairwise (fun i j=>Disjoint (U i : Set Q) (U j : Set Q))) :
    ActualSpinOriginalFiniteFaceAttachment Q I (fun i=>OriginalRegularFiniteWindow (C i) (a i)) where
  face i := originalRegularFiniteFace (C i) (a i)
  closedFace i := isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const
  tails := U
  positive i := (charts i).trans (originalRegularFinitePositiveWindow (C i) (a i)).symm
  disjoint := separated

theorem the_same_physical_closed_regular_cuts_make_the_attachment_of_all_actual_finite_angular_faces_hausdorff
    [T2Space Q] [∀ i,T2Space (C i)]
    (U : I→TopologicalSpace.Opens Q) (a : I→ℝ) (positive : ∀i,0<a i)
    (charts : ∀i,U i≃ₜ C i×Ioo (0:ℝ) (a i))
    (separated : Pairwise (fun i j=>Disjoint (U i : Set Q) (U j : Set Q)))
    (closedCut : ∀i,∃ b : ℝ, 0<b ∧ ∀r : ℝ,0<r → r<b → IsClosed {q : Q | ∃h:q∈U i,((charts i) ⟨q,h⟩).2.val≤r}) :
    let D := theSameActualRegularFiniteFaceAttachment U a charts separated
    T2Space D.Space := by
  intro D
  apply D.hausdorffFromSameClosedOldAndFiniteFaceSeparation
  rintro x ⟨i,z⟩
  let T (r : ℝ) := {q : Q | ∃h:q∈U i,((charts i) ⟨q,h⟩).2.val≤r}
  obtain ⟨d,dp,H⟩ := closedCut i
  let c := min (a i) d
  have cp : 0<c := lt_min (positive i) dp
  have cd : c≤d := min_le_right _ _
  have margin : ∃r:ℝ,0<r ∧ r<d ∧ x∉T r := by
    by_cases hx : x∈U i
    · let R := ((charts i) ⟨x,hx⟩).2.val
      have hR : 0<R := ((charts i) ⟨x,hx⟩).2.property.1
      have H0 := half_pos (lt_min cp hR)
      have Hc : (min c R)/2<c := lt_of_lt_of_le (half_lt_self (lt_min cp hR)) (min_le_left c R)
      have HR : (min c R)/2<R := lt_of_lt_of_le (half_lt_self (lt_min cp hR)) (min_le_right c R)
      refine ⟨(min c R)/2,H0,Hc.trans_le cd,?_⟩
      rintro ⟨h,y⟩
      exact (not_le_of_gt HR) y
    · exact ⟨c/2,half_pos cp,(half_lt_self cp).trans_le cd,fun h=>hx h.choose⟩
  obtain ⟨r,r0,rd,nx⟩ := margin
  let P := {b : OriginalRegularFiniteWindow (C i) (a i) | b.2.val<r}
  have po : IsOpen P := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have z0 : z.val.2.val=0 := z.property
  have zP : z.val∈P := by change z.val.2.val<r; rwa [z0]
  refine ⟨D.old '' (T r)ᶜ,D.collar i '' P,D.old_openEmbedding.isOpenMap _ (H r r0 rd).isOpen_compl,
    (D.collar_openEmbedding i).isOpenMap _ po,⟨x,nx,rfl⟩,⟨z.val,zP,D.collar_on_seam i z⟩,?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨q,hq,rfl⟩ ⟨b,hb,eb⟩
  obtain ⟨y,yq,xy⟩ := (D.collar_eq_old i b q).mp eb
  have bP : b.2.val<r := hb
  have rr : (D.positive i y).val.2.val<r := xy.symm ▸ bP
  have br : ((charts i) y).2.val<r := rr
  have qU : q∈U i := yq ▸ y.property
  have Y : (⟨q,qU⟩ : U i)=y := Subtype.ext yq.symm
  exact hq ⟨qU,by rw [Y]; exact br.le⟩

#print axioms ActualSpinOriginalFiniteFaceAttachment.secondCountableOfActualOldAndMarkedFiniteWindows
#print axioms the_same_physical_closed_regular_cuts_make_the_attachment_of_all_actual_finite_angular_faces_hausdorff
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
