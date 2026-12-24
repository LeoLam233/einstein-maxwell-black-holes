import C30RSeatSpin.OriginalPhysicalTheSameCompactCutAndItsLocalBoundarySpinCocycleProduceTheWholeOriginalMarkedSpinAndADMFrameR2

/-! Each original depth is cut at its own genuine value. Its angle read
is an open piece of the true boundary, and the original immersion
of that piece is unchanged. Thus its local Spin data can be used in
the old atlas without selecting any new angular carrier or comparing
quaternions across different ends. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {X ι : Type*} {Y : ι→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (Y i)]

def actualOldAngularCutInclusion (C : ∀i,ActualTopologicalProductCollar X (Y i)) (b : ι→ℝ)
    (hb : ∀i,(C i).lower<b i) (i : ι) : C(Y i,X) :=
  ⟨fun y=>((C i).coordinates.symm (y,⟨b i,hb i⟩)).val,
    continuous_subtype_val.comp ((C i).coordinates.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩

theorem the_actual_local_spin_books_on_each_original_cut_angle_transfer_to_the_same_entire_native_boundary
    {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}
    (C : ∀i,ActualTopologicalProductCollar X (Y i)) (b : ι→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset ι)
    (L : ∀i : J,ActualOriginalLocalBoundarySpinFrames A o (actualOldAngularCutInclusion C b hb i.val) (Y i.val)) :
    let B := actualDistinctOriginalCutBoundary C b J
    let f : C(B,X) := ⟨fun y=>y.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
    Nonempty (ActualOriginalLocalBoundarySpinFrames A o f (Σ i : J,Y i.val)) := by
  classical
  intro B f
  let P (i : J) : Set B := f ⁻¹' ((C i.val).U : Set X)
  have Po (i : J) : IsOpen (P i) := (C i.val).U.isOpen.preimage f.continuous
  let read (i : J) : C(P i,Y i.val) :=
    ⟨fun y=>((C i.val).coordinates ⟨f y.val,y.property⟩).1,
      continuous_fst.comp ((C i.val).coordinates.continuous.comp
        ((f.continuous.comp continuous_subtype_val).subtype_mk _))⟩
  have coverP (y : B) : ∃i : J,y∈P i := by
    obtain ⟨i,hi,yi,_⟩ := y.property
    exact ⟨⟨i,hi⟩,yi⟩
  have uniq (i j : J) {y : B} (hi : y∈P i) (hj : y∈P j) : i=j := by
    by_contra ne
    exact Set.disjoint_left.mp (sep (fun eq=>ne (Subtype.ext eq))) hi hj
  have exactValue (i : J) (y : B) (hy : y∈P i) :
      actualOldAngularCutInclusion C b hb i.val (read i ⟨y,hy⟩)=f y := by
    obtain ⟨j,hj,yj,eq⟩ := y.property
    have e : i=⟨j,hj⟩ := uniq i ⟨j,hj⟩ hy yj
    have e' : i.val=j := congrArg Subtype.val e
    subst j
    let u : (C i.val).U := ⟨f y,hy⟩
    have h : ((C i.val).coordinates u).2=⟨b i.val,hb i.val⟩ := Subtype.ext eq
    change ((C i.val).coordinates.symm (((C i.val).coordinates u).1,⟨b i.val,hb i.val⟩)).val=f y
    rw [←h]
    exact congrArg Subtype.val ((C i.val).coordinates.symm_apply_apply u)
  let Idx := Σ i : J,Y i.val
  let U (i : Idx) : Set B := {y|∃ h : y∈P i.fst,read i.fst ⟨y,h⟩∈(L i.fst).U i.snd}
  have opened (i : Idx) : IsOpen (U i) := by
    let W := (read i.fst) ⁻¹' (L i.fst).U i.snd
    have oW : IsOpen W := ((L i.fst).open_U i.snd).preimage (read i.fst).continuous
    have e : (Subtype.val : P i.fst→B) '' W=U i := by
      ext y
      exact ⟨by
        rintro ⟨z,hz,rfl⟩
        exact ⟨z.property,hz⟩,by
        rintro ⟨hy,hr⟩
        exact ⟨⟨y,hy⟩,hr,rfl⟩⟩
    rw [←e]
    exact (Po i.fst).isOpenMap_subtype_val W oW
  have cov (y : B) : ∃ i : Idx,y∈U i := by
    obtain ⟨k,hk⟩ := coverP y
    obtain ⟨i,hi⟩ := (L k).cover (read k ⟨y,hk⟩)
    exact ⟨⟨k,i⟩,hk,hi⟩
  have sub (i : Idx) {y : B} (hy : y∈U i) : y∈P i.fst := by
    obtain ⟨h,_⟩ := hy
    exact h
  have reads (i : Idx) {y : B} (hy : y∈U i) :
      read i.fst ⟨y,sub i hy⟩∈(L i.fst).U i.snd := by
    obtain ⟨h,d⟩ := hy
    exact d
  let M (i : Idx) (p : X) (y : B) : SpinRealMatrix :=
    if h : y∈P i.fst then (L i.fst).mat i.snd p (read i.fst ⟨y,h⟩) else 1
  have val (i : Idx) (p : X) (y : B) (h : y∈P i.fst) :
      M i p y=(L i.fst).mat i.snd p (read i.fst ⟨y,h⟩) := dif_pos h
  let spin (i j : Idx) (y : B) : NativeSpinQuaternion :=
    if e : i.fst=j.fst then
      if h : y∈P i.fst then (L i.fst).spin i.snd (e.symm ▸ j.snd) (read i.fst ⟨y,h⟩) else actualSpinQOne
    else actualSpinQOne
  have spinVal (i : J) (l m : Y i.val) (y : B) (h : y∈P i) :
      spin ⟨i,l⟩ ⟨i,m⟩ y=(L i).spin l m (read i ⟨y,h⟩) := by
    unfold spin
    rw [dif_pos rfl,dif_pos h]
  refine ⟨{
    U := U
    open_U := opened
    cover := cov
    mat := M
    cont := ?_
    ortho := ?_
    det := ?_
    chart := ?_
    spin := spin
    spin_cont := ?_
    spin_norm := ?_
    comparison := ?_
    spin_cocycle := ?_ }⟩
  · intro i p
    let T := U i∩f ⁻¹' (A.chart p).source
    let a (y : T) : P i.fst := ⟨y.val,sub i y.property.1⟩
    have ac : Continuous a := continuous_subtype_val.subtype_mk _
    have aa (y : T) : read i.fst (a y)∈(L i.fst).U i.snd ∩
        (actualOldAngularCutInclusion C b hb i.fst.val) ⁻¹' (A.chart p).source := by
      refine ⟨reads i y.property.1,?_⟩
      change actualOldAngularCutInclusion C b hb i.fst.val (read i.fst (a y))∈(A.chart p).source
      rw [exactValue i.fst y.val (sub i y.property.1)]
      exact y.property.2
    have ct := ((L i.fst).cont i.snd p).comp_continuous ((read i.fst).continuous.comp ac) aa
    exact continuousOn_iff_continuous_domRestrict.mpr
      (ct.congr (fun y=>(val i p y.val (sub i y.property.1)).symm))
  · intro i p y hi hp
    rw [val i p y (sub i hi)]
    exact (L i.fst).ortho i.snd p (read i.fst ⟨y,sub i hi⟩) (reads i hi)
      (by rwa [exactValue i.fst y (sub i hi)])
  · intro i p y hi hp
    rw [val i p y (sub i hi)]
    exact (L i.fst).det i.snd p (read i.fst ⟨y,sub i hi⟩) (reads i hi)
      (by rwa [exactValue i.fst y (sub i hi)])
  · intro i p q y hi hp hq
    rw [val i p y (sub i hi),val i q y (sub i hi),←exactValue i.fst y (sub i hi)]
    exact (L i.fst).chart i.snd p q (read i.fst ⟨y,sub i hi⟩) (reads i hi)
      (by rwa [exactValue i.fst y (sub i hi)]) (by rwa [exactValue i.fst y (sub i hi)])
  · intro I J₀
    obtain ⟨i,l⟩ := I
    obtain ⟨j,m⟩ := J₀
    by_cases e : i=j
    · subst j
      let T := U ⟨i,l⟩∩U ⟨i,m⟩
      let a (y : T) : P i := ⟨y.val,sub ⟨i,l⟩ y.property.1⟩
      have ac : Continuous a := continuous_subtype_val.subtype_mk _
      have aa (y : T) : read i (a y)∈(L i).U l∩(L i).U m :=
        ⟨reads ⟨i,l⟩ y.property.1,reads ⟨i,m⟩ y.property.2⟩
      have ct := ((L i).spin_cont l m).comp_continuous ((read i).continuous.comp ac) aa
      exact continuousOn_iff_continuous_domRestrict.mpr
        (ct.congr (fun y=>(spinVal i l m y.val (sub ⟨i,l⟩ y.property.1)).symm))
    · intro y hy
      exact (e (uniq i j (sub ⟨i,l⟩ hy.1) (sub ⟨j,m⟩ hy.2))).elim
  · rintro ⟨i,l⟩ ⟨j,m⟩ y hi hj
    have e := uniq i j (sub ⟨i,l⟩ hi) (sub ⟨j,m⟩ hj)
    subst j
    rw [spinVal i l m y (sub ⟨i,l⟩ hi)]
    exact (L i).spin_norm l m (read i ⟨y,sub ⟨i,l⟩ hi⟩) (reads ⟨i,l⟩ hi) (reads ⟨i,m⟩ hj)
  · rintro ⟨i,l⟩ ⟨j,m⟩ p y hi hj hp
    have e := uniq i j (sub ⟨i,l⟩ hi) (sub ⟨j,m⟩ hj)
    subst j
    rw [spinVal i l m y (sub ⟨i,l⟩ hi),val ⟨i,l⟩ p y (sub ⟨i,l⟩ hi),val ⟨i,m⟩ p y (sub ⟨i,m⟩ hj)]
    exact (L i).comparison l m p (read i ⟨y,sub ⟨i,l⟩ hi⟩) (reads ⟨i,l⟩ hi) (reads ⟨i,m⟩ hj)
      (by rwa [exactValue i y (sub ⟨i,l⟩ hi)])
  · rintro ⟨i,l⟩ ⟨j,m⟩ ⟨k,n⟩ y hi hj hk
    have e := uniq i j (sub ⟨i,l⟩ hi) (sub ⟨j,m⟩ hj)
    have e' := uniq i k (sub ⟨i,l⟩ hi) (sub ⟨k,n⟩ hk)
    subst j
    subst k
    rw [spinVal i l m y (sub ⟨i,l⟩ hi),spinVal i m n y (sub ⟨i,m⟩ hj),spinVal i l n y (sub ⟨i,l⟩ hi)]
    exact (L i).spin_cocycle l m n (read i ⟨y,sub ⟨i,l⟩ hi⟩)
      (reads ⟨i,l⟩ hi) (reads ⟨i,m⟩ hj) (reads ⟨i,n⟩ hk)

variable [T2Space X] [LocallyCompactSpace X] [ChartedSpace SpaceModel X] [SimplyConnectedSpace X]

theorem the_same_actual_disjoint_cuts_with_their_own_local_angle_lifts_supply_one_original_marked_spin_and_true_ADM_frame
    {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}
    (C : ∀i,ActualTopologicalProductCollar X (Y i)) (b : ι→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset ι)
    (compact : IsCompact (originalDistinctAngularEndCut C b J))
    (L : ∀i : J,ActualOriginalLocalBoundarySpinFrames A o (actualOldAngularCutInclusion C b hb i.val) (Y i.val))
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p z,z∈(A.chart p).target → o.sign p z*o.sign p z=1)
    (sym : ∀p z,z∈(A.chart p).target→∀ a b,A.metric p z a b=A.metric p z b a)
    (pos : ∀p z,z∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ADMpoint : X) :
    ∃ S : ActualC30RMarkedSpinLift A,
      (∀p z,S.coframe p z=actualPhysicalOrientedSpinCoframe (o.sign p z) (A.metric p z)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame S (A.chart ADMpoint)) := by
  obtain ⟨B₀⟩ := the_actual_local_spin_books_on_each_original_cut_angle_transfer_to_the_same_entire_native_boundary C b hb sep J L
  exact the_same_actual_compact_cut_and_its_local_boundary_spin_comparisons_supply_the_whole_original_atlas_and_true_uncut_ADM_frame
    C b hb sep J compact connected unit sym pos diff ADMpoint B₀

#print axioms the_actual_local_spin_books_on_each_original_cut_angle_transfer_to_the_same_entire_native_boundary
#print axioms the_same_actual_disjoint_cuts_with_their_own_local_angle_lifts_supply_one_original_marked_spin_and_true_ADM_frame
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
