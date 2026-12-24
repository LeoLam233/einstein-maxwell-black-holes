import C30RSeatSpin.OriginalPhysicalTheSameClosedRegularRimTailsMakeTheirActualWholeAngularAttachmentHausdorffBeforeDoublingR2
import integration_tod3.SpinActualTheOriginalFiniteCompactFaceCollarsConstructOneBoundaryHeightWithNoExtraGlobalFunction

/-! Use the very same attached finite angular faces to choose the
compact-height double. Every positive point projects to the original
Q event, and every added point is on its physical seam. Close to an
actual face, the normalized signed height uses that regular radius,
not the old logarithmic coordinate or a reselected phase. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology TopologicalSpace SpinEnd
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

def actualFinitePositiveGraphOfItsOriginalHeight
    {S : Type*} [TopologicalSpace S] (b : S→ℝ) (bc : Continuous b) (bn : ∀x,0≤b x) :
    {x : S | 0<b x}≃ₜ {z : ActualSpinCompactHeightDouble b | 0<actualSpinSignedCompactHeightDouble b z} where
  toFun x := ⟨actualSpinOriginalToCompactHeightDouble b bn x.val,x.property⟩
  invFun z := ⟨actualSpinProjectCompactHeightDouble b z.val,by
    change 0<b z.val.val.1
    rw [←z.val.property,abs_of_pos z.property]
    exact z.property⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (((abs_of_pos z.property).symm.trans z.val.property).symm)
  continuous_toFun := (((continuous_id.prodMk bc).subtype_mk _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

variable {Q I Ω : Type*} {C : I→Type*}
  [TopologicalSpace Q] [∀i,TopologicalSpace (C i)] [TopologicalSpace Ω] [CompactSpace Ω] [Fintype I]

theorem the_same_actual_finite_gravity_angular_attachment_supplies_the_single_original_boundary_height_and_an_exact_positive_half_orbit_reader
    [T2Space Q] [∀ i,T2Space (C i)]
    (U : I→TopologicalSpace.Opens Q) (L a : I→ℝ) (Lp : ∀i,0<L i)
    (ap : ∀i,0<a i) (small : ∀i,2*a i<L i)
    (charts : ∀i,U i≃ₜ C i×Ioo (0:ℝ) (L i))
    (separated : Pairwise (fun i j=>Disjoint (U i : Set Q) (U j : Set Q)))
    (angular : ∀i,C i≃ₜΩ)
    (closedCut : ∀i,∃ d : ℝ,0<d ∧ ∀r : ℝ,0<r → r<d →
      IsClosed {q : Q | ∃ h:q∈U i,((charts i) ⟨q,h⟩).2.val≤r}) :
    let D := theSameActualRegularFiniteFaceAttachment U L charts separated
    let V := fun i=>range (D.collar i)
    let room (i : I) : V i≃ₜ C i×Ico (0:ℝ) (L i) :=
      (D.collar_openEmbedding i).isEmbedding.toHomeomorph.symm
    let orig (i : I) : V i≃ₜ Ω×Ico (0:ℝ) (L i) :=
      (room i).trans ((angular i).prodCongr (Homeomorph.refl _))
    let b := actualSpinOriginalFiniteCompactBoundaryHeight V L a orig
    let X := ActualSpinCompactHeightDouble b
    let Po := {x : X | 0<actualSpinSignedCompactHeightDouble b x}
    Continuous b ∧ (∀x,0≤b x) ∧ IsCompact {x | b x=0} ∧
      (∀x,b x=0 ↔ x∉range D.old) ∧
      (∀ (i : I) (z : D.Space),∀h : z∈V i,(room i ⟨z,h⟩).2.val≤a i → b z=(room i ⟨z,h⟩).2.val/(2*a i)) ∧
      ∃E : Po≃ₜ Q,∀q,actualSpinProjectCompactHeightDouble b (E.symm q).val=D.old q := by
  intro D V room orig b X Po
  letI : T2Space D.Space :=
    the_same_physical_closed_regular_cuts_make_the_attachment_of_all_actual_finite_angular_faces_hausdorff
      U L Lp charts separated closedCut
  have exactRoom (i : I) (p : V i) : D.collar i (room i p)=p.val :=
    congrArg Subtype.val (((D.collar_openEmbedding i).isEmbedding.toHomeomorph).apply_symm_apply p)
  have rad (i : I) (p : V i) : (orig i p).2.val=(room i p).2.val := rfl
  have top :=
    actual_spin_the_finitely_many_original_disjoint_compact_faces_pay_one_global_signed_double_with_their_exact_boundary_and_normal_scale
      V (fun i=>(D.collar_openEmbedding i).isOpen_range) L a ap small orig (fun _ _ h=>D.distinct_collar_ranges h)
  obtain ⟨bc,bn,comp,edge,smallScale⟩ := top
  have same (x : D.Space) : b x=0 ↔ x∉range D.old := by
    constructor
    · intro hx
      rintro ⟨q,hq⟩
      obtain ⟨i,h,r⟩ := (edge x).mp hx
      have r0 : (room i ⟨x,h⟩).2.val=0 := (rad i ⟨x,h⟩).symm.trans r
      have E : D.collar i (room i ⟨x,h⟩)=D.old q := (exactRoom i ⟨x,h⟩).trans hq.symm
      obtain ⟨y,_,out⟩ := (D.collar_eq_old i _ q).mp E
      have out0 : (D.positive i y).val.2.val=0 := by rw [out,r0]
      have not0 : (D.positive i y).val.2.val≠0 := (D.positive i y).property
      exact not0 out0
    · intro hx
      rcases D.whole_actual_carrier_is_covered x with old|⟨i,⟨v,hv⟩⟩
      · exact (hx old).elim
      · have rv : room i ⟨x,⟨v,hv⟩⟩=v := D.collar_injective i ((exactRoom i ⟨x,⟨v,hv⟩⟩).trans hv.symm)
        have z : v∈D.face i := by
          by_contra nv
          let w : ↥((D.face i)ᶜ : Set (OriginalRegularFiniteWindow (C i) (L i))) := ⟨v,nv⟩
          exact hx ⟨((D.positive i).symm w).val,(D.collar_on_positive i w).symm.trans hv⟩
        have z0 : v.2.val=0 := z
        exact (edge x).mpr ⟨i,⟨v,hv⟩,(rad i _).trans (by rw [rv,z0])⟩
  have eq : range D.old={x : D.Space | 0<b x} := by
    ext x
    constructor
    · intro hx
      exact lt_of_le_of_ne (bn x) (fun e=>((same x).mp e.symm) hx)
    · intro hx
      by_contra hn
      exact (ne_of_gt hx) ((same x).mpr hn)
  let old : Q≃ₜ range D.old := D.old_openEmbedding.isEmbedding.toHomeomorph
  let put := (old.trans (Homeomorph.setCongr eq)).trans (actualFinitePositiveGraphOfItsOriginalHeight b bc bn)
  refine ⟨bc,bn,comp,same,?_,put.symm,?_⟩
  · intro i z h zr
    exact smallScale i z h zr
  · intro q
    change ((old q).val)=D.old q
    rfl

#print axioms the_same_actual_finite_gravity_angular_attachment_supplies_the_single_original_boundary_height_and_an_exact_positive_half_orbit_reader
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
