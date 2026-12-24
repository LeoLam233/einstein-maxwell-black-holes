import C30RSeatSpin.OriginalPhysicalAProperActualDiskRimArcCanBePlacedOnItsOwnExactMarkedHalfDiskDiameter

/-! Glue precisely one shared marked interval of two physical disks. The
resulting disk stays on their actual union. Its boundary loses exactly
the open seam and retains the two original seam endpoints. New rooms
may subsequently be attached along any of the remaining marked arcs. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

def actualNativeSeamEndpoints
    {X : Type*} [TopologicalSpace X] {P Q : Set X}
    (S : actualNativeAngularDiameter≃ₜ ↥(P∩Q : Set X)) : Set X :=
  { (S ⟨-1,le_rfl,by norm_num⟩).val, (S ⟨1,by norm_num,le_rfl⟩).val }

private theorem actual_signed_angular_half_disk_is_compact (s : ℝ) :
    IsCompact (actualSignedNativeAngularHalfDisk s) :=
  (isCompact_closedBall (0:ℂ) 1).inter_right (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))

theorem the_actual_union_of_the_two_native_aligned_half_disks_is_a_disk_whose_rim_drops_exactly_the_open_physical_seam
    {X : Type*} [TopologicalSpace X] [T2Space X] {P Q : Set X}
    (E₀ : ActualAngularClosedDisk≃ₜ P) (E₁ : ActualAngularClosedDisk≃ₜ Q)
    (S : actualNativeAngularDiameter≃ₜ ↥(P∩Q : Set X))
    (L : actualSignedNativeAngularHalfDisk 1≃ₜ P)
    (R : actualSignedNativeAngularHalfDisk (-1)≃ₜ Q)
    (leftSeam : ∀t,(L (actualHalfDiskMarkedDiameter 1 t)).val=(S t).val)
    (rightSeam : ∀t,(R (actualHalfDiskMarkedDiameter (-1) t)).val=(S t).val)
    (leftRim : ∀z,(L z).val∈actualNativeDiskRimInCarrier E₀↔
      z.val∈ActualAngularDiskRim∨z.val.im=0)
    (rightRim : ∀z,(R z).val∈actualNativeDiskRimInCarrier E₁↔
      z.val∈ActualAngularDiskRim∨z.val.im=0) :
    ∃ E : ActualAngularClosedDisk≃ₜ ↥(P∪Q : Set X), ∀ z,z.val∈ActualAngularDiskRim↔
      (E z).val∈((actualNativeDiskRimInCarrier E₀\Q)∪(actualNativeDiskRimInCarrier E₁\P))∪
        actualNativeSeamEndpoints S := by
  classical
  let D := ActualAngularClosedDisk
  let A := actualSignedNativeAngularHalfDisk 1
  let B := actualSignedNativeAngularHalfDisk (-1)
  let U : Set X := P∪Q
  let dL := actualHalfDiskMarkedDiameter 1
  let dR := actualHalfDiskMarkedDiameter (-1)
  let rL (x : ↥A) : D := ⟨x.val,x.property.1⟩
  let rR (x : ↥B) : D := ⟨x.val,x.property.1⟩
  let pL (x : ↥A) : ↥U := ⟨(L x).val,Or.inl (L x).property⟩
  let pR (x : ↥B) : ↥U := ⟨(R x).val,Or.inr (R x).property⟩
  let p : ↥A⊕↥B→↥U := Sum.elim pL pR
  let q : ↥A⊕↥B→D := Sum.elim rL rR
  letI : CompactSpace ↥A := isCompact_iff_compactSpace.mp (actual_signed_angular_half_disk_is_compact 1)
  letI : CompactSpace ↥B := isCompact_iff_compactSpace.mp (actual_signed_angular_half_disk_is_compact (-1))
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)
  have pc : Continuous p := continuous_sum_dom.mpr
    ⟨(continuous_subtype_val.comp L.continuous).subtype_mk _,
      (continuous_subtype_val.comp R.continuous).subtype_mk _⟩
  have qc : Continuous q := continuous_sum_dom.mpr
    ⟨continuous_subtype_val.subtype_mk _,continuous_subtype_val.subtype_mk _⟩
  have qs : Surjective q := by
    intro z
    by_cases sign : 0≤z.val.im
    · exact ⟨.inl ⟨z.val,z.property,by simpa using sign⟩,Subtype.ext rfl⟩
    · exact ⟨.inr ⟨z.val,z.property,by simpa using (le_of_lt (lt_of_not_ge sign))⟩,Subtype.ext rfl⟩
  have ps : Surjective p := by
    intro z
    rcases z.property with hz|hz
    · exact ⟨.inl (L.symm ⟨z.val,hz⟩),Subtype.ext (congrArg (fun z : ↥P=>z.val) (L.apply_symm_apply _))⟩
    · exact ⟨.inr (R.symm ⟨z.val,hz⟩),Subtype.ext (congrArg (fun z : ↥Q=>z.val) (R.apply_symm_apply _))⟩
  have alignL (x : ↥A) (xQ : (L x).val∈Q) :
      ∃t,x=dL t ∧ (L x).val=(S t).val := by
    let z : ↥(P∩Q : Set X) := ⟨(L x).val,(L x).property,xQ⟩
    let t := S.symm z
    have value : (S t).val=(L x).val := congrArg Subtype.val (S.apply_symm_apply z)
    refine ⟨t,L.injective (Subtype.ext (value.symm.trans (leftSeam t).symm)),value.symm⟩
  have alignR (x : ↥B) (xP : (R x).val∈P) :
      ∃t,x=dR t ∧ (R x).val=(S t).val := by
    let z : ↥(P∩Q : Set X) := ⟨(R x).val,xP,(R x).property⟩
    let t := S.symm z
    have value : (S t).val=(R x).val := congrArg Subtype.val (S.apply_symm_apply z)
    refine ⟨t,R.injective (Subtype.ext (value.symm.trans (rightSeam t).symm)),value.symm⟩
  have cross (x : ↥A) (y : ↥B) : rL x=rR y↔pL x=pR y := by
    constructor
    · intro eq
      have read : x.val=y.val := congrArg Subtype.val eq
      obtain ⟨t,ht⟩ := (both_actual_half_disks_read_their_shared_diameter_without_any_fold_or_axis_exception x.val).1
        ⟨x.property,read.symm ▸ y.property⟩
      have xt : x=dL t := Subtype.ext ht
      have yt : y=dR t := Subtype.ext (read.symm.trans ht)
      apply Subtype.ext
      change (L x).val=(R y).val
      rw [xt,yt,leftSeam,rightSeam]
    · intro eq
      have trueEq : (L x).val=(R y).val := congrArg Subtype.val eq
      obtain ⟨t,xt,xread⟩ := alignL x (trueEq.symm ▸ (R y).property)
      have yr : (R y).val=(S t).val := trueEq.symm.trans xread
      have yt : y=dR t := R.injective (Subtype.ext (yr.trans (rightSeam t).symm))
      exact Subtype.ext ((congrArg Subtype.val xt).trans (congrArg Subtype.val yt).symm)
  have fibres (x y : ↥A⊕↥B) : q x=q y↔p x=p y := by
    rcases x with x|x <;> rcases y with y|y
    · change rL x=rL y↔pL x=pL y
      exact ⟨fun h=>congrArg pL (Subtype.ext (congrArg (fun z : D=>z.val) h)),
        fun h=>congrArg rL (L.injective (Subtype.ext (congrArg (fun z : ↥U=>z.val) h)))⟩
    · exact cross x y
    · exact ⟨fun h=>((cross y x).1 h.symm).symm,fun h=>((cross y x).2 h.symm).symm⟩
    · change rR x=rR y↔pR x=pR y
      exact ⟨fun h=>congrArg pR (Subtype.ext (congrArg (fun z : D=>z.val) h)),
        fun h=>congrArg rR (R.injective (Subtype.ext (congrArg (fun z : ↥U=>z.val) h)))⟩
  let f (z : D) := p (Classical.choose (qs z))
  have fp (z : ↥A⊕↥B) : f (q z)=p z :=
    (fibres _ _).1 (Classical.choose_spec (qs (q z)))
  have fc : Continuous f := by
    apply (qc.isClosedMap.isQuotientMap qc qs).continuous_iff.mpr
    have eq : f ∘ q=p := funext fp
    rwa [eq]
  have fi : Injective f := by
    rintro x y h
    obtain ⟨a,rfl⟩ := qs x
    obtain ⟨b,rfl⟩ := qs y
    rw [fp,fp] at h
    exact (fibres a b).2 h
  have fs : Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := ps z
    exact ⟨q x,fp x⟩
  let E := (show Continuous (Equiv.ofBijective f ⟨fi,fs⟩) from fc).homeoOfEquivCompactToT2
  let M : Set X := ((actualNativeDiskRimInCarrier E₀\Q)∪(actualNativeDiskRimInCarrier E₁\P))∪
    actualNativeSeamEndpoints S
  have ends (t : actualNativeAngularDiameter) :
      (S t).val∈actualNativeSeamEndpoints S↔ t.val= -1∨t.val=1 := by
    change (S t).val=(S ⟨-1,le_rfl,by norm_num⟩).val∨
      (S t).val=(S ⟨1,by norm_num,le_rfl⟩).val ↔ _
    constructor
    · rintro (left|right)
      · exact Or.inl (congrArg Subtype.val (S.injective (Subtype.ext left)))
      · exact Or.inr (congrArg Subtype.val (S.injective (Subtype.ext right)))
    · rintro (left|right)
      · exact Or.inl (congrArg (fun t : actualNativeAngularDiameter=>(S t).val) (Subtype.ext left))
      · exact Or.inr (congrArg (fun t : actualNativeAngularDiameter=>(S t).val) (Subtype.ext right))
  have markM (t : actualNativeAngularDiameter) :
      (S t).val∈M↔(S t).val∈actualNativeSeamEndpoints S := by
    constructor
    · rintro ((⟨_,no⟩|⟨_,no⟩)|he)
      · exact (no (S t).property.2).elim
      · exact (no (S t).property.1).elim
      · exact he
    · exact Or.inr
  have mQ (t : X) (out : t∉Q) : t∉actualNativeSeamEndpoints S := by
    rintro (h|h)
    · exact out (h.symm ▸ (S ⟨-1,le_rfl,by norm_num⟩).property.2)
    · exact out (h.symm ▸ (S ⟨1,by norm_num,le_rfl⟩).property.2)
  have mP (t : X) (out : t∉P) : t∉actualNativeSeamEndpoints S := by
    rintro (h|h)
    · exact out (h.symm ▸ (S ⟨-1,le_rfl,by norm_num⟩).property.1)
    · exact out (h.symm ▸ (S ⟨1,by norm_num,le_rfl⟩).property.1)
  refine ⟨E,?_⟩
  intro w
  obtain ⟨a,eq⟩ := qs w
  have read : E w=p a := by
    change f w=p a
    rw [←eq,fp]
  rw [read,←eq]
  rcases a with x|x
  · change x.val∈ActualAngularDiskRim↔(L x).val∈M
    by_cases lc : (L x).val∈Q
    · obtain ⟨t,xt,xread⟩ := alignL x lc
      rw [xread,markM,ends,xt,the_actual_marked_diameter_is_on_the_whole_round_rim_exactly_at_its_two_original_endpoints]
    · have axis : x.val.im≠0 := by
        intro zero
        have k : x.val∈B := ⟨x.property.1,by change 0≤(-1:ℝ)*x.val.im; rw [zero,mul_zero]⟩
        obtain ⟨t,ht⟩ := (both_actual_half_disks_read_their_shared_diameter_without_any_fold_or_axis_exception x.val).1
          ⟨x.property,k⟩
        have xdia : x=dL t := Subtype.ext ht
        exact lc (by rw [xdia,leftSeam]; exact (S t).property.2)
      have left : (L x).val∈actualNativeDiskRimInCarrier E₀↔x.val∈ActualAngularDiskRim :=
        (leftRim x).trans ⟨fun h=>h.resolve_right axis,Or.inl⟩
      constructor
      · intro h
        exact Or.inl (Or.inl ⟨left.2 h,lc⟩)
      · rintro ((⟨same,_⟩|⟨_,no⟩)|he)
        · exact left.1 same
        · exact (no (L x).property).elim
        · exact (mQ _ lc he).elim
  · change x.val∈ActualAngularDiskRim↔(R x).val∈M
    by_cases lc : (R x).val∈P
    · obtain ⟨t,xt,xread⟩ := alignR x lc
      rw [xread,markM,ends,xt,the_actual_marked_diameter_is_on_the_whole_round_rim_exactly_at_its_two_original_endpoints]
    · have axis : x.val.im≠0 := by
        intro zero
        have k : x.val∈A := ⟨x.property.1,by change 0≤(1:ℝ)*x.val.im; rw [zero,mul_zero]⟩
        obtain ⟨t,ht⟩ := (both_actual_half_disks_read_their_shared_diameter_without_any_fold_or_axis_exception x.val).1
          ⟨k,x.property⟩
        have xdia : x=dR t := Subtype.ext ht
        exact lc (by rw [xdia,rightSeam]; exact (S t).property.1)
      have right : (R x).val∈actualNativeDiskRimInCarrier E₁↔x.val∈ActualAngularDiskRim :=
        (rightRim x).trans ⟨fun h=>h.resolve_right axis,Or.inl⟩
      constructor
      · intro h
        exact Or.inl (Or.inr ⟨right.2 h,lc⟩)
      · rintro ((⟨_,no⟩|⟨same,_⟩)|he)
        · exact (no (R x).property).elim
        · exact right.1 same
        · exact (mP _ lc he).elim

#print axioms the_actual_union_of_the_two_native_aligned_half_disks_is_a_disk_whose_rim_drops_exactly_the_open_physical_seam
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
