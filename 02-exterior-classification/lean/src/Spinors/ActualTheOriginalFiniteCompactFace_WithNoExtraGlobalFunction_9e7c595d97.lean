import integration_tod3.SpinActualTheRealCompactFaceDoubleIsTheClosedTwoGraphsOfOneOriginalBoundaryDefiningHeight
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Construct the height of the actual two-graph double from the
given finitely many disjoint physical boundary collars of the single
original section. The normal height is bounded at a compact collar
band, normalized linearly near each original face, and replaced by
one locally constant outside. Ends and their separate proper depth
functions are neither re-labelled nor truncated by this operation. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11700000

def actualSpinOnePhysicalBoundaryHeightProfile (a z : ℝ) : ℝ :=
  let θ := Real.smoothTransition (z/a-1)
  (1-θ)*(z/(2*a))+θ

theorem actual_spin_the_original_boundary_height_profile_is_smooth_and_linear_near_its_true_face
    (a : ℝ) (ap : 0<a) :
    ContDiff ℝ ∞ (actualSpinOnePhysicalBoundaryHeightProfile a) ∧
    (∀ z,z≤a→actualSpinOnePhysicalBoundaryHeightProfile a z=z/(2*a)) ∧
    (∀ z,2*a≤z→actualSpinOnePhysicalBoundaryHeightProfile a z=1) ∧
    ∀ z,0≤z→0≤actualSpinOnePhysicalBoundaryHeightProfile a z ∧
      (actualSpinOnePhysicalBoundaryHeightProfile a z=0↔z=0) := by
  let θ := fun z : ℝ=>Real.smoothTransition (z/a-1)
  have θs : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const a).sub contDiff_const)
  have θl (z : ℝ) (h : z≤a) : θ z=0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact sub_nonpos.mpr ((div_le_iff₀ ap).mpr (by rwa [one_mul]))
  have θr (z : ℝ) (h : 2*a≤z) : θ z=1 := by
    apply Real.smoothTransition.one_of_one_le
    have e : (2:ℝ)≤z/a := (le_div_iff₀ ap).mpr h
    linarith only [e]
  have L (z : ℝ) (h : z≤a) : actualSpinOnePhysicalBoundaryHeightProfile a z=z/(2*a) := by
    change (1-θ z)*(z/(2*a))+θ z=_
    rw [θl z h,sub_zero,one_mul,add_zero]
  refine ⟨((contDiff_const.sub θs).mul (contDiff_id.div_const _)).add θs,L,fun z h=>?_,fun z hz=>?_⟩
  · change (1-θ z)*(z/(2*a))+θ z=1
    rw [θr z h,sub_self,zero_mul,zero_add]
  · let p := z/(2*a)
    have pp : 0<2*a := by positivity
    have θ₀ : 0≤θ z := Real.smoothTransition.nonneg _
    have θ₁ : θ z≤1 := Real.smoothTransition.le_one _
    have P : 0≤p := div_nonneg hz pp.le
    change 0≤(1-θ z)*p+θ z ∧ ((1-θ z)*p+θ z=0↔z=0)
    have M : 0≤(1-θ z)*p := mul_nonneg (sub_nonneg.mpr θ₁) P
    refine ⟨add_nonneg M θ₀,?_⟩
    constructor
    · intro r
      have Z : θ z=0 := by linarith only [M,θ₀,r]
      rw [Z,sub_zero,one_mul,add_zero] at r
      exact (div_eq_zero_iff.mp r).resolve_right pp.ne'
    · intro r
      subst z
      rw [θl 0 ap.le]
      simp [p]

variable {S Ω : Type*} [TopologicalSpace S] [T2Space S] [TopologicalSpace Ω] [CompactSpace Ω]

def actualSpinOneOriginalCompactBoundaryHeight (U : Set S) (L a : ℝ) (C : U ≃ₜ Ω×Ico (0:ℝ) L) : S→ℝ := by
  classical
  exact fun x=>if h : x∈U then actualSpinOnePhysicalBoundaryHeightProfile a (C ⟨x,h⟩).2.val else 1

theorem actual_spin_a_genuine_original_compact_boundary_collar_pays_its_nonnegative_global_height_and_its_exact_small_normal_clock
    (U : Set S) (uo : IsOpen U) (L a : ℝ) (ap : 0<a) (small : 2*a<L)
    (C : U ≃ₜ Ω×Ico (0:ℝ) L) :
    let b := actualSpinOneOriginalCompactBoundaryHeight U L a C
    Continuous b ∧ (∀ x,0≤b x) ∧
    (∀ x,b x=0↔∃ h : x∈U,(C ⟨x,h⟩).2.val=0) ∧
    (∀ x (h : x∈U),(C ⟨x,h⟩).2.val≤a→b x=(C ⟨x,h⟩).2.val/(2*a)) ∧
    ∀ x,x∉U→b x=1 := by
  classical
  intro b
  obtain ⟨ps,pl,pr,pz⟩ := actual_spin_the_original_boundary_height_profile_is_smooth_and_linear_near_its_true_face a ap
  let f : Ω×Icc (0:ℝ) (2*a)→S := fun y=>
    (C.symm (y.1,⟨y.2.val,y.2.property.1,y.2.property.2.trans_lt small⟩)).val
  let K := range f
  have Kc : IsCompact K := by
    let _ : CompactSpace (Icc (0:ℝ) (2*a)) := isCompact_iff_compactSpace.mp isCompact_Icc
    have F : Continuous f := continuous_subtype_val.comp (C.symm.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
    exact isCompact_range F
  have KU : K⊆U := fun _ ⟨z,h⟩=>h ▸ (C.symm (z.1,⟨z.2.val,z.2.property.1,z.2.property.2.trans_lt small⟩)).property
  have Kread (x : S) (h : x∈U) (e : (C ⟨x,h⟩).2.val≤2*a) : x∈K := by
    let y := C ⟨x,h⟩
    refine ⟨(y.1,⟨y.2.val,y.2.property.1,e⟩),?_⟩
    have Y : (y.1,(⟨y.2.val,y.2.property.1,e.trans_lt small⟩ : Ico (0:ℝ) L))=y :=
      Prod.ext rfl (Subtype.ext rfl)
    change (C.symm (y.1,⟨y.2.val,y.2.property.1,e.trans_lt small⟩)).val=x
    rw [Y]
    exact congrArg Subtype.val (C.symm_apply_apply ⟨x,h⟩)
  have br (x : S) (h : x∈U) : b x=actualSpinOnePhysicalBoundaryHeightProfile a (C ⟨x,h⟩).2.val :=
    dite_eq_left h
  have bo (x : S) (h : x∉U) : b x=1 := dite_eq_right h
  have bk (x : S) (h : x∉K) : b x=1 := by
    by_cases xu : x∈U
    · rw [br x xu]
      exact pr _ (lt_of_not_ge (fun u=>h (Kread x xu u))).le
    · exact bo x xu
  have sc : Continuous (fun x : U=>b x.val) := by
    have q : Continuous (fun x : U=>(C x).2.val) := continuous_subtype_val.comp (continuous_snd.comp C.continuous)
    exact (ps.continuous.comp q).congr (fun x=>(br x.val x.property).symm)
  have cu : ContinuousOn b U := continuousOn_iff_continuous_domRestrict.mpr sc
  have cc : Continuous b := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x∈U
    · exact cu.continuousAt (uo.mem_nhds h)
    · have o := Kc.isClosed.isOpen_compl.mem_nhds (show x∉K from fun z=>h (KU z))
      apply (continuousAt_const : ContinuousAt (fun _ : S=>(1:ℝ)) x).congr_of_eventuallyEq
      exact Filter.mem_of_superset o (fun y hy=>bk y hy)
  refine ⟨cc,fun x=>?_,fun x=>?_,fun x h e=>(br x h).trans (pl _ e),bo⟩
  · by_cases h : x∈U
    · rw [br x h]
      exact (pz _ (C ⟨x,h⟩).2.property.1).1
    · rw [bo x h]
      exact zero_le_one
  · by_cases h : x∈U
    · rw [br x h,(pz _ (C ⟨x,h⟩).2.property.1).2]
      exact ⟨fun e=>⟨h,e⟩,fun ⟨_,e⟩=>e⟩
    · rw [bo x h]
      exact ⟨fun e=>(one_ne_zero e).elim,fun ⟨g,_⟩=>(h g).elim⟩

#print axioms actual_spin_a_genuine_original_compact_boundary_collar_pays_its_nonnegative_global_height_and_its_exact_small_normal_clock

variable {I : Type*} [Fintype I]

def actualSpinOriginalFiniteCompactBoundaryHeight
    (U : I→Set S) (L a : I→ℝ) (C : ∀ i,U i ≃ₜ Ω×Ico (0:ℝ) (L i)) (x : S) : ℝ :=
  1-∑ i, (1-actualSpinOneOriginalCompactBoundaryHeight (U i) (L i) (a i) (C i) x)

theorem actual_spin_the_finitely_many_original_disjoint_compact_faces_pay_one_global_signed_double_with_their_exact_boundary_and_normal_scale
    (U : I→Set S) (uo : ∀ i,IsOpen (U i)) (L a : I→ℝ) (ap : ∀ i,0<a i) (small : ∀ i,2*a i<L i)
    (C : ∀ i,U i ≃ₜ Ω×Ico (0:ℝ) (L i)) (sep : Pairwise (fun i j=>Disjoint (U i) (U j))) :
    let b := actualSpinOriginalFiniteCompactBoundaryHeight U L a C
    let K := {x | b x=0}
    Continuous b ∧ (∀ x,0≤b x) ∧ IsCompact K ∧
    (∀ x,x∈K↔∃ (i : I) (h : x∈U i),(C i ⟨x,h⟩).2.val=0) ∧
    ∀ i x (h : x∈U i),(C i ⟨x,h⟩).2.val≤a i→b x=(C i ⟨x,h⟩).2.val/(2*a i) := by
  classical
  intro b K
  let H := fun i=>actualSpinOneOriginalCompactBoundaryHeight (U i) (L i) (a i) (C i)
  have Q (i : I) := actual_spin_a_genuine_original_compact_boundary_collar_pays_its_nonnegative_global_height_and_its_exact_small_normal_clock
    (U i) (uo i) (L i) (a i) (ap i) (small i) (C i)
  have onSide (i : I) (x : S) (hx : x∈U i) : b x=H i x := by
    change 1-Finset.univ.sum (fun j : I=>1-H j x)=H i x
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ h
      have xj : x∉U j := fun z=>Set.disjoint_left.mp (sep h) z hx
      have v : H j x=1 := (Q j).2.2.2.2 x xj
      rw [v,sub_self]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have off (x : S) (hx : ∀ i,x∉U i) : b x=1 := by
    change 1-Finset.univ.sum (fun i : I=>1-H i x)=1
    have e (i : I) : 1-H i x=0 := by
      have v : H i x=1 := (Q i).2.2.2.2 x (hx i)
      rw [v,sub_self]
    simp only [e,Finset.sum_const_zero,sub_zero]
  have Hc (i : I) : Continuous (H i) := (Q i).1
  have sumCont (T : Finset I) : Continuous (fun x : S=>T.sum (fun i=>1-H i x)) := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : S=>(0:ℝ)))
    | @insert i T h ih =>
      simp only [Finset.sum_insert h]
      exact (continuous_const.sub (Hc i)).add ih
  have bc : Continuous b := continuous_const.sub (sumCont Finset.univ)
  have nn (x : S) : 0≤b x := by
    by_cases z : ∃ i,x∈U i
    · obtain ⟨i,h⟩ := z
      rw [onSide i x h]
      exact (Q i).2.1 x
    · rw [off x (not_exists.mp z)]
      exact zero_le_one
  have read (x : S) : x∈K↔∃ (i : I) (h : x∈U i),(C i ⟨x,h⟩).2.val=0 := by
    change b x=0↔_
    constructor
    · intro Z
      by_contra! h
      have o (i : I) : x∉U i := by
        intro hx
        have e : H i x=0 := (onSide i x hx).symm.trans Z
        obtain ⟨r,s⟩ := ((Q i).2.2.1 x).mp e
        exact h i r s
      exact one_ne_zero ((off x o).symm.trans Z)
    · rintro ⟨i,h,e⟩
      rw [onSide i x h]
      exact ((Q i).2.2.1 x).mpr ⟨h,e⟩
  let p := fun (i : I) (y : Ω)=>
    ((C i).symm (y,⟨0,le_rfl,(mul_pos (by norm_num) (ap i)).trans (small i)⟩)).val
  have pc (i : I) : Continuous (p i) := continuous_subtype_val.comp
    ((C i).symm.continuous.comp (continuous_id.prodMk continuous_const))
  have B : K=⋃ i,range (p i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,h,q⟩ := (read x).mp hx
      let y := C i ⟨x,h⟩
      have r : (y.1,(⟨0,le_rfl,(mul_pos (by norm_num) (ap i)).trans (small i)⟩ : Ico (0:ℝ) (L i)))=y :=
        Prod.ext rfl (Subtype.ext q.symm)
      refine mem_iUnion.mpr ⟨i,y.1,?_⟩
      change _=x
      unfold p
      rw [r]
      exact congrArg Subtype.val ((C i).symm_apply_apply ⟨x,h⟩)
    · intro hx
      obtain ⟨i,y,rfl⟩ := mem_iUnion.mp hx
      apply (read _).mpr
      let z : Ω×Ico (0:ℝ) (L i) := (y,⟨0,le_rfl,(mul_pos (by norm_num) (ap i)).trans (small i)⟩)
      refine ⟨i,((C i).symm z).property,?_⟩
      exact congrArg (fun w : Ω×Ico (0:ℝ) (L i)=>w.2.val) ((C i).apply_symm_apply z)
  have Kc : IsCompact K := B.symm ▸ isCompact_iUnion (fun i=>isCompact_range (pc i))
  exact ⟨bc,nn,Kc,read,fun i x h r=>(onSide i x h).trans ((Q i).2.2.2.1 x h r)⟩

#print axioms actual_spin_the_finitely_many_original_disjoint_compact_faces_pay_one_global_signed_double_with_their_exact_boundary_and_normal_scale
end
end EMClassification.Tod3.SpinEnd
