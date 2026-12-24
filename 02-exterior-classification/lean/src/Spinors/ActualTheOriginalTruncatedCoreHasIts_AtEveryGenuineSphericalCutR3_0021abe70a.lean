import integration_tod3.SpinActualTruncatedCoreSimplyConnected

/-!
The genuine compact truncation is a core with a real boundary, not an
arbitrary compact set. In every one of its own collar charts the
inward height is the difference from the literal cut height. The
open part of the core away from these spheres has no boundary. These
are geometric inputs for a relative triangulation of the original
core; the triangulation itself is not assumed in any statement here.
-/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def actualSpinNativeCutSphere (C : ActualTopologicalProductCollar X Y) (b : ℝ)
    (hb : C.lower<b) : Set X :=
  Set.range (fun a : Y=>(C.coordinates.symm (a,⟨b,hb⟩)).val)

theorem actual_spin_inside_one_true_original_collar_the_core_cut_is_exactly_its_own_radial_inequality
    (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) (J : Finset I)
    (i : I) (hi : i∈J) (x : (C i).U) :
    x.val∈actualCollarTruncationCore C b J ↔ ((C i).coordinates x).2.val≤b i := by
  constructor
  · intro core
    exact core i hi x.property
  · intro r j hj v
    by_cases e : j=i
    · subst j
      exact r
    · exact (Set.disjoint_left.mp (sep e) v x.property).elim

def actualSpinTrueCoreCollarRoom (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ)
    (J : Finset I) (i : I) : TopologicalSpace.Opens (actualCollarTruncationCore C b J) :=
  ⟨Subtype.val ⁻¹' ((C i).U:Set X),(C i).U.isOpen.preimage continuous_subtype_val⟩

def actualSpinTrueCoreInwardCollarChart
    (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) (J : Finset I)
    (i : I) (hi : i∈J) :
    (actualSpinTrueCoreCollarRoom C b J i) ≃ₜ Y×Ico 0 (b i-(C i).lower) := by
  let Room := actualSpinTrueCoreCollarRoom C b J i
  let k : Room→(C i).U := fun q=>⟨q.val.val,q.property⟩
  let x : Room→Y×Ioi (C i).lower := (C i).coordinates ∘ k
  have r (q : Room) : (x q).2.val≤b i :=
    (actual_spin_inside_one_true_original_collar_the_core_cut_is_exactly_its_own_radial_inequality C b sep J i hi (k q)).mp q.val.property
  let L : Room→Y×Ico 0 (b i-(C i).lower) :=
    fun q=>((x q).1,⟨b i-(x q).2.val,sub_nonneg.mpr (r q),sub_lt_sub_left (x q).2.property _⟩)
  let v : Y×Ico 0 (b i-(C i).lower)→Y×Ioi (C i).lower :=
    fun z=>(z.1,⟨b i-z.2.val,by
      change (C i).lower < b i-z.2.val
      apply lt_sub_iff_add_lt.mpr
      rw [add_comm]
      exact lt_sub_iff_add_lt.mp z.2.property.2⟩)
  let u : Y×Ico 0 (b i-(C i).lower)→(C i).U := (C i).coordinates.symm ∘ v
  have uR (z : Y×Ico 0 (b i-(C i).lower)) : (u z).val∈actualCollarTruncationCore C b J := by
    apply (actual_spin_inside_one_true_original_collar_the_core_cut_is_exactly_its_own_radial_inequality C b sep J i hi (u z)).mpr
    change ((C i).coordinates ((C i).coordinates.symm (v z))).2.val≤b i
    rw [(C i).coordinates.apply_symm_apply]
    exact sub_le_self _ z.2.property.1
  let B : Y×Ico 0 (b i-(C i).lower)→Room := fun z=>⟨⟨(u z).val,uR z⟩,(u z).property⟩
  have vc : Continuous v :=
    continuous_fst.prodMk ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have uc : Continuous u := (C i).coordinates.symm.continuous.comp vc
  have kc : Continuous k := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have xc : Continuous x := (C i).coordinates.continuous.comp kc
  refine { toFun:=L, invFun:=B, left_inv:=?_, right_inv:=?_, continuous_toFun:=?_, continuous_invFun:=?_ }
  · intro q
    apply Subtype.ext
    apply Subtype.ext
    have same : v (L q)=x q := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change b i-(b i-(x q).2.val)=(x q).2.val
        exact sub_sub_cancel _ _
    change ((C i).coordinates.symm (v (L q))).val=q.val.val
    rw [same,show x q=(C i).coordinates (k q) from rfl,(C i).coordinates.symm_apply_apply]
  · intro z
    have same : x (B z)=v z := by
      change (C i).coordinates (k (B z))=v z
      rw [show k (B z)=u z from Subtype.ext rfl]
      exact (C i).coordinates.apply_symm_apply _
    apply Prod.ext
    · exact congrArg (fun u : Y×Ioi (C i).lower=>u.1) same
    · apply Subtype.ext
      change b i-(x (B z)).2.val=z.2.val
      rw [same]
      change b i-(b i-z.2.val)=z.2.val
      exact sub_sub_cancel _ _
  · exact (continuous_fst.comp xc).prodMk
      ((continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp xc))).subtype_mk _)
  · exact ((continuous_subtype_val.comp uc).subtype_mk _).subtype_mk _

theorem actual_spin_the_cut_sphere_is_exactly_inward_height_zero_in_its_own_open_relative_core_chart
    (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) (J : Finset I)
    (i : I) (hi : i∈J) (q : actualSpinTrueCoreCollarRoom C b J i) :
    q.val.val∈actualSpinNativeCutSphere (C i) (b i) (hb i) ↔
      (actualSpinTrueCoreInwardCollarChart C b sep J i hi q).2.val=0 := by
  let u : (C i).U := ⟨q.val.val,q.property⟩
  unfold actualSpinNativeCutSphere
  have f : (actualSpinTrueCoreInwardCollarChart C b sep J i hi q).2.val=
      b i-((C i).coordinates u).2.val := rfl
  rw [f]
  constructor
  · rintro ⟨a,eq⟩
    have v : (C i).coordinates u=(a,⟨b i,hb i⟩) := by
      have p : u=(C i).coordinates.symm (a,⟨b i,hb i⟩) := Subtype.ext eq.symm
      rw [p,(C i).coordinates.apply_symm_apply]
    rw [v,sub_self]
  · intro hz
    have ht : ((C i).coordinates u).2.val=b i := (sub_eq_zero.mp hz).symm
    refine ⟨((C i).coordinates u).1,?_⟩
    have p : (((C i).coordinates u).1,⟨b i,hb i⟩)=(C i).coordinates u := by
      apply Prod.ext
      · rfl
      · exact Subtype.ext ht.symm
    exact (congrArg (fun z : Y×Ioi (C i).lower=>((C i).coordinates.symm z).val) p).trans
      (congrArg Subtype.val ((C i).coordinates.symm_apply_apply u))

#print axioms actual_spin_inside_one_true_original_collar_the_core_cut_is_exactly_its_own_radial_inequality
#print axioms actualSpinTrueCoreInwardCollarChart
theorem actual_spin_the_whole_truncation_is_closed_has_exactly_its_original_cut_spheres_as_boundary_and_no_two_boundary_labels_meet
    (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) (J : Finset I) :
    let K:=actualCollarTruncationCore C b J
    IsClosed K ∧ frontier K=(⋃i : J,actualSpinNativeCutSphere (C i) (b i) (hb i)) ∧
      Pairwise (fun i j=>Disjoint (actualSpinNativeCutSphere (C i) (b i) (hb i)) (actualSpinNativeCutSphere (C j) (b j) (hb j))) := by
  classical
  intro K
  let Deep : I→Set X := fun i=>Subtype.val '' {q : (C i).U | b i<((C i).coordinates q).2.val}
  let RimDeep : I→Set X := fun i=>{x : X | ∃ h : x∈(C i).U,b i≤((C i).coordinates ⟨x,h⟩).2.val}
  let Rim : I→Set X := fun i=>actualSpinNativeCutSphere (C i) (b i) (hb i)
  have DeepO (i : I) : IsOpen (Deep i) :=
    (C i).U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_snd.comp (C i).coordinates.continuous)))
  have RimDeepC (i : I) : IsClosed (RimDeep i) := (C i).closedTail (b i) (hb i)
  have rm (i : I) (x : X) :
      x∈Rim i ↔ ∃ h : x∈(C i).U,((C i).coordinates ⟨x,h⟩).2.val=b i := by
    constructor
    · rintro ⟨a,rfl⟩
      let u := (C i).coordinates.symm (a,⟨b i,hb i⟩)
      exact ⟨u.property,congrArg (fun p : Y×Ioi (C i).lower=>p.2.val)
        ((C i).coordinates.apply_symm_apply (a,⟨b i,hb i⟩))⟩
    · rintro ⟨h,hh⟩
      let u : (C i).U := ⟨x,h⟩
      refine ⟨((C i).coordinates u).1,?_⟩
      have eq : (((C i).coordinates u).1,⟨b i,hb i⟩)=(C i).coordinates u := by
        apply Prod.ext
        · rfl
        · exact Subtype.ext hh.symm
      exact (congrArg (fun z : Y×Ioi (C i).lower=>((C i).coordinates.symm z).val) eq).trans
        (congrArg Subtype.val ((C i).coordinates.symm_apply_apply u))
  have deepEq : Kᶜ=⋃i : J,Deep i := by
    ext x
    constructor
    · intro hx
      change ¬ ∀ i∈J,∀ h : x∈(C i).U,((C i).coordinates ⟨x,h⟩).2.val≤b i at hx
      obtain ⟨i,neg⟩ := not_forall.mp hx
      have hi : i∈J := by
        by_contra nh
        exact neg (fun h=>(nh h).elim)
      have z : ¬ ∀u : x∈(C i).U,((C i).coordinates ⟨x,u⟩).2.val≤b i := fun e=>neg (fun _=>e)
      obtain ⟨u,deep⟩ := not_forall.mp z
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,⟨⟨x,u⟩,lt_of_not_ge deep,rfl⟩⟩
    · intro hx h
      obtain ⟨i,u,deep,rfl⟩ := mem_iUnion.mp hx
      exact not_lt_of_ge (h i.val i.property u.property) deep
  have ck : IsClosed K := by
    apply isOpen_compl_iff.mp
    rw [deepEq]
    exact isOpen_iUnion (fun i : J=>DeepO i.val)
  have strictlyInterior (x : X) (inK : x∈K) (miss : x∉⋃i : J,Rim i) : x∈interior K := by
    let W : Set X := (⋃i : J,RimDeep i)ᶜ
    have Wo : IsOpen W := (isClosed_iUnion_of_finite (fun i : J=>RimDeepC i.val)).isOpen_compl
    have hx : x∈W := by
      intro e
      obtain ⟨i,u,high⟩ := mem_iUnion.mp e
      have low := inK i.val i.property u
      exact miss (mem_iUnion.mpr ⟨i,(rm i.val x).mpr ⟨u,le_antisymm low high⟩⟩)
    apply mem_interior_iff_mem_nhds.mpr
    have n : W∈𝓝 x := Wo.mem_nhds hx
    apply mem_of_superset n
    intro y hy i hi hr
    exact le_of_not_ge (fun too=>hy (mem_iUnion.mpr ⟨⟨i,hi⟩,hr,too⟩))
  have border (i : I) (hi : i∈J) (a : Y) :
      ((C i).coordinates.symm (a,⟨b i,hb i⟩)).val ∈ frontier K := by
    let u := (C i).coordinates.symm (a,⟨b i,hb i⟩)
    have cut : (C i).coordinates u=(a,⟨b i,hb i⟩) := (C i).coordinates.apply_symm_apply _
    have HK : u.val∈K := by
      apply (actual_spin_inside_one_true_original_collar_the_core_cut_is_exactly_its_own_radial_inequality C b sep J i hi u).mpr
      simp only [cut,le_refl]
    change u.val∈closure K \ interior K
    refine ⟨subset_closure HK,?_⟩
    intro inside
    let f : Ioi (C i).lower→X := fun d=>((C i).coordinates.symm (a,d)).val
    have fc : Continuous f :=
      continuous_subtype_val.comp ((C i).coordinates.symm.continuous.comp (continuous_const.prodMk continuous_id))
    let A : Set ℝ := Subtype.val '' (f ⁻¹' interior K)
    have Ao : IsOpen A := (isOpen_Ioi.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_interior.preimage fc))
    have hbA : b i∈A := ⟨⟨b i,hb i⟩,inside,rfl⟩
    obtain ⟨e,he,aff⟩ := Metric.isOpen_iff.mp Ao (b i) hbA
    have ep : 0<e/2 := half_pos he
    have zB : b i+e/2 ∈ Metric.ball (b i) e := by
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos ep]
      exact half_lt_self he
    obtain ⟨z,zK,hz⟩ := aff zB
    let v := (C i).coordinates.symm (a,z)
    have vb := (actual_spin_inside_one_true_original_collar_the_core_cut_is_exactly_its_own_radial_inequality C b sep J i hi v).mp (interior_subset zK)
    change ((C i).coordinates ((C i).coordinates.symm (a,z))).2.val≤_ at vb
    rw [(C i).coordinates.apply_symm_apply] at vb
    change z.val≤b i at vb
    rw [hz] at vb
    exact (not_lt_of_ge vb) (lt_add_of_pos_right _ ep)
  refine ⟨ck,?_,?_⟩
  · ext x
    constructor
    · intro xF
      change x∈closure K \ interior K at xF
      exact by_contra (fun miss=>
        xF.2 (strictlyInterior x (ck.closure_eq ▸ xF.1) miss))
    · intro hx
      obtain ⟨i,a,rfl⟩ := mem_iUnion.mp hx
      exact border i.val i.property a
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro x xi xj
    exact Set.disjoint_left.mp (sep ne) ((rm i x).mp xi).choose ((rm j x).mp xj).choose

#print axioms actual_spin_the_whole_truncation_is_closed_has_exactly_its_original_cut_spheres_as_boundary_and_no_two_boundary_labels_meet
#print axioms actual_spin_the_cut_sphere_is_exactly_inward_height_zero_in_its_own_open_relative_core_chart
end
end EMClassification.Tod3.SpinObstruction
