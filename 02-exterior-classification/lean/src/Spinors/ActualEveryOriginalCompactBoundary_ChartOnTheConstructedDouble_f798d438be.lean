import integration_tod3.SpinActualTheRealCompactFaceDoubleIsTheClosedTwoGraphsOfOneOriginalBoundaryDefiningHeight

/-! A real original collar supplies the crossing atlas of the double
constructed as two closed graphs. The inverse uses the original
collar at |t| and then the genuinely signed coordinate t. This
produces the local signed product without an assumed double or an
assumed two-sided homeomorphism. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7100000

variable {S Ω : Type*} [TopologicalSpace S] [TopologicalSpace Ω]

def actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct (b : S→ℝ) (U : Set S) :
    Set (ActualSpinCompactHeightDouble b) := actualSpinProjectCompactHeightDouble b ⁻¹' U

def actualSpinTrueSignedCompactDoubleCrossingProduct
    (b : S→ℝ) (U : Set S) (L : ℝ) (C : U ≃ₜ Ω×Ico (0:ℝ) L)
    (read : ∀ x : U,(C x).2.val=b x.val) :
    actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b U ≃ₜ Ω×Ioo (-L) L := by
  let V := actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b U
  let π : V→U := fun y=>⟨actualSpinProjectCompactHeightDouble b y.val,y.property⟩
  let t : V→ℝ := fun y=>actualSpinSignedCompactHeightDouble b y.val
  have mag (y : V) : |t y|=(C (π y)).2.val := y.val.property.trans (read (π y)).symm
  have cap (y : V) : t y∈Ioo (-L) L := by
    apply abs_lt.mp
    rw [mag]
    exact (C (π y)).2.property.2
  let j : V→Ω×Ioo (-L) L := fun y=>((C (π y)).1,⟨t y,cap y⟩)
  let Uabs : Ω×Ioo (-L) L→Ω×Ico (0:ℝ) L :=
    fun y=>(y.1,⟨|y.2.val|,⟨abs_nonneg _,abs_lt.mpr y.2.property⟩⟩)
  let base : Ω×Ioo (-L) L→U := C.symm ∘ Uabs
  have B (y : Ω×Ioo (-L) L) : C (base y)=Uabs y := C.apply_symm_apply (Uabs y)
  have absB (y : Ω×Ioo (-L) L) : |y.2.val|=b (base y).val := by
    have R := read (base y)
    rw [B] at R
    exact R
  let j' : Ω×Ioo (-L) L→V := fun y=>⟨⟨((base y).val,y.2.val),absB y⟩,(base y).property⟩
  have l (y : V) : Uabs (j y)=C (π y) := Prod.ext rfl (Subtype.ext (mag y))
  have Lf (y : V) : j' (j y)=y := by
    have K : base (j y)=π y := by
      change C.symm (Uabs (j y))=π y
      rw [l,C.symm_apply_apply]
    apply Subtype.ext
    apply Subtype.ext
    change ((base (j y)).val,(j y).2.val)=((π y).val,t y)
    exact Prod.ext (congrArg Subtype.val K) rfl
  have Rf (y : Ω×Ioo (-L) L) : j (j' y)=y := by
    have K : π (j' y)=base y := Subtype.ext rfl
    have F : (j (j' y)).1=y.1 := by
      change (C (π (j' y))).1=y.1
      rw [K]
      exact congrArg Prod.fst (B y)
    have T : (j (j' y)).2=y.2 := by
      apply Subtype.ext
      change t (j' y)=y.2.val
      rfl
    exact Prod.ext F T
  have cπ : Continuous π := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have ct : Continuous t := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have cj : Continuous j := (continuous_fst.comp (C.continuous.comp cπ)).prodMk (ct.subtype_mk _)
  have q : Continuous (fun y : Ω×Ioo (-L) L=>y.2.val) := continuous_subtype_val.comp continuous_snd
  have ua : Continuous Uabs := continuous_fst.prodMk (q.abs.subtype_mk _)
  have cb : Continuous base := C.symm.continuous.comp ua
  have cj' : Continuous j' := (((continuous_subtype_val.comp cb).prodMk q).subtype_mk _).subtype_mk _
  exact ⟨⟨j,j',Lf,Rf⟩,cj,cj'⟩

theorem actual_spin_the_true_signed_crossing_chart_reads_the_same_angular_label_and_signed_physical_height_on_every_point
    (b : S→ℝ) (U : Set S) (L : ℝ) (C : U ≃ₜ Ω×Ico (0:ℝ) L)
    (read : ∀ x : U,(C x).2.val=b x.val)
    (y : actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b U) :
    let J := actualSpinTrueSignedCompactDoubleCrossingProduct b U L C read
    (J y).1=(C ⟨actualSpinProjectCompactHeightDouble b y.val,y.property⟩).1 ∧
      (J y).2.val=actualSpinSignedCompactHeightDouble b y.val := ⟨rfl,rfl⟩

theorem actual_spin_the_genuine_crossing_room_is_open_in_the_same_real_double
    (b : S→ℝ) (U : Set S) (uo : IsOpen U) :
    IsOpen (actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b U) :=
  uo.preimage (continuous_fst.comp continuous_subtype_val)

#print axioms actualSpinTrueSignedCompactDoubleCrossingProduct
#print axioms actual_spin_the_true_signed_crossing_chart_reads_the_same_angular_label_and_signed_physical_height_on_every_point
end
end EMClassification.Tod3.SpinEnd
