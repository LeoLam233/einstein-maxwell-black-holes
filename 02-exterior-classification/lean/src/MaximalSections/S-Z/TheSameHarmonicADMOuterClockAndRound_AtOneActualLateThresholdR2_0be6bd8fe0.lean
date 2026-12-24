import C30RTod5TheSameOriginalHarmonicADMEndKeepsItsLiteralCartesianWriterAndItsSmoothLogPolarCollarR2
import C30RTod5TheSameActualHarmonicFarProductSuppliesItsWholeOriginalStationaryClockAndMatchingApertureR4
import C30RTod5TheGenuineWholePhysicalLogEndBookSuppliesItsOwnNativeStationaryClockWindowsR4

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.C30RSeatSpinStationaryCofinality
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The unchanged marked harmonic ADM chart supplies its original affine stationary clock and the rounded outer filling chart at once. Only the original far marking is replaced; every genuine inner room keeps its old depth and start. The true original harmonic points pay the exact zero cut at every late clock threshold. -/
theorem c30rTod5_the_original_harmonic_far_writer_and_true_affine_clock_join_the_same_counted_inner_rooms_while_keeping_its_actual_cartesian_chart_domains
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    {I : Type*} (R : ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
    (r : ℝ) (r0 : H.R<r)
    (raw : (R.room none : Set (OrbitSpace H.flow H.outside))=
      H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖})
    (read : ∀ u:H.FarLabel,r<‖u.val‖→R.depth none (H.actualTailQuotient u)=Real.log ‖u.val‖) :
    let Q := OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨finrank_euclideanSpace_fin⟩
    ∃ (B : ℝ) (k : OpenPartialHomeomorph Q SpaceModel)
      (e : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
      (C : ActualGraphNativeLogClockCollars Q (Option I)),
      ∃ A : C30RTod5ActualDeepEndClock D (C.above none (C.start none)) (C.depth none),
      A.t=c30rTod5OriginalADMAffineClock D ∧
      (∀ a:ℝ,∃ S:ℝ,∀ y:SpaceModel,S<‖y‖→
        ∃ p:H.actualOutsideOpen,
          p.val=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y) ∧
          (D.product.symm p).2∈C.above none a ∧ A.t p.val=0) ∧
      0<B ∧ e.target=Ioi (Real.log B)×ˢ(univ : Set ActualEndUnitSphere) ∧
      Real.log B<C.start none ∧ (C.room none : Set Q)=e.source ∧
      C.depth none=(fun q=>(e q).1) ∧ e.source⊆(R.room none : Set Q) ∧
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ e e.source ∧
      ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ e.symm e.target ∧
      (∀ q∈e.source,(e q).1=Real.log ‖k q‖ ∧ (e q).2.val=‖k q‖⁻¹ • k q) ∧
      (∀ w∈e.target,e.symm w=k.symm (Real.exp w.1 • w.2.val) ∧
        (D.product (0,e.symm w)).val=
          restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
            (restTimeWrittenSlice τ (Real.exp w.1 • w.2.val))) ∧
      (∃ R₀:ℝ,R₀<B ∧ D.productRadius≤R₀ ∧ D.cutRadius≤R₀ ∧ k.target={y|R₀<‖y‖} ∧
        e.source={q|q∈k.source∧B<‖k q‖} ∧
        ContMDiffOn CutModel CutModel ∞ k k.source ∧ ContMDiffOn CutModel CutModel ∞ k.symm k.target ∧
        ∀y∈k.target,(D.product (0,k.symm y)).val=
          restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) ∧
      ∀ i : I,C.room (some i)=R.room (some i) ∧ C.start (some i)=R.start (some i) ∧
        C.depth (some i)=R.depth (some i) := by
  classical
  let Q := OrbitSpace H.flow H.outside
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨finrank_euclideanSpace_fin⟩
  let Raw (b : ℝ) : Set Q := H.actualTailQuotient '' {u:H.FarLabel | b<‖u.val‖}
  let J : Set Q := ⋃ i : I,(R.above (some i) (R.start (some i)) : Set Q)
  have Jo : IsOpen J := isOpen_iUnion (fun i=>(R.above (some i) (R.start (some i))).isOpen)
  have initial : IsCompact (((R.above none (R.start none) : Set Q)∪J)ᶜ) := by
    convert R.initialComplement using 1
    apply congrArg (fun U : Set Q=>Uᶜ)
    ext q
    constructor
    · rintro (h|h)
      · exact mem_iUnion.mpr ⟨none,h⟩
      · obtain ⟨i,h⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨some i,h⟩
    · intro h
      obtain ⟨i,h⟩ := mem_iUnion.mp h
      cases i with
      | none => exact Or.inl h
      | some i => exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)
  have rc : 0<r := (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).trans r0
  have rc' (b : ℝ) (h : r<b) :
      Raw b=(R.above none (Real.log b) : Set Q) := by
    have bp : 0<b := rc.trans h
    ext q
    constructor
    · rintro ⟨u,hu,rfl⟩
      have uB : b<‖u.val‖ := hu
      have uR := h.trans uB
      refine ⟨raw.symm ▸ ⟨u,uR,rfl⟩,?_⟩
      change Real.log b<R.depth none (H.actualTailQuotient u)
      rw [read u uR]
      exact Real.log_lt_log bp uB
    · intro X
      have n : q∈(R.room none : Set Q) := X.1
      rw [raw] at n
      obtain ⟨u,Z,rfl⟩ := n
      refine ⟨u,?_,rfl⟩
      have W : Real.log b<R.depth none (H.actualTailQuotient u) := X.2
      rw [read u Z] at W
      have W' := Real.exp_lt_exp.mpr W
      change b<‖u.val‖
      simpa only [Real.exp_log bp,Real.exp_log (rc.trans Z)] using W'
  have old (b : ℝ) (hb : R.start none≤b) :
      IsCompact (((R.above none b : Set Q)∪J)ᶜ) := by
    let U : Set Q := ((R.above none b : Set Q)∪J)ᶜ
    have UC : IsClosed U := ((R.above none b).isOpen.union Jo).isClosed_compl
    apply (initial.union (R.compactSlab none b hb)).of_isClosed_subset UC
    intro q Qq
    by_cases Kq : q∈(R.above none (R.start none) : Set Q)
    · right
      exact ⟨Kq.1,Kq.2.le,le_of_not_gt (fun e=>Qq (Or.inl ⟨Kq.1,e⟩))⟩
    · left
      rintro (F|F)
      · exact Kq F
      · exact Qq (Or.inr F)
  have rawLate : ∃ r₀,∀ b≥r₀,IsCompact (Raw b∪J)ᶜ := by
    let h := max (r+1) (Real.exp (R.start none))
    refine ⟨h,fun b hb=>?_⟩
    have rr : r<b := (lt_add_one r).trans_le ((le_max_left _ _).trans hb)
    have s : R.start none≤Real.log b :=
      (Real.le_log_iff_exp_le (rc.trans rr)).mpr ((le_max_right _ _).trans hb)
    rw [rc' b rr]
    exact old _ s
  obtain ⟨R₀,B,k,e,rP,rD,RB,bp,kt,ks,ki,cut,eSource,inRaw,et,eS,eI,eR,eW,late⟩ :=
    c30rTod5_the_same_original_ADM_receipt_produces_one_cofinal_harmonic_cartesian_reader_and_its_own_smooth_log_polar_reader_together H τ D r
  have tail(q:Q)(Qq:q∈k.source)(l:B<‖k q‖) : ∃ u:H.FarLabel,H.actualTailQuotient u=q := by
    have w : q∈e.source := by rw [eSource];exact ⟨Qq,l⟩
    obtain ⟨u,_,eq⟩:=inRaw w
    exact ⟨u,eq⟩
  obtain ⟨T,BT,clock,eqClock,aff⟩ :=
    c30rTod5_one_unchanged_harmonic_outer_product_pays_its_full_actual_deep_clock_and_the_original_true_zero_time_cut
      D R₀ B rP rD RB bp k kt cut tail ks ki
  let b := Real.log T+1
  have Tp:0<T:=bp.trans BT
  have br : Real.log B<b := (Real.log_lt_log bp BT).trans (lt_add_one _)
  have logT : Real.log T<b := lt_add_one _
  have loc : e.source⊆(R.room none : Set Q) := by rw [raw]; exact inRaw
  let room : Option I→TopologicalSpace.Opens Q
    | none => ⟨e.source,e.open_source⟩
    | some i => R.room (some i)
  let depth : Option I→Q→ℝ
    | none => fun q=>(e q).1
    | some i => R.depth (some i)
  let start : Option I→ℝ
    | none => b
    | some i => R.start (some i)
  have slab (a : ℝ) : IsCompact (e.source∩(fun q=>(e q).1) ⁻¹' Icc b a) := by
    let U : Set (ℝ×ActualEndUnitSphere) := Icc b a×ˢuniv
    have cap : IsCompact U := isCompact_Icc.prod (by
      letI : CompactSpace ActualEndUnitSphere :=
        isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) (1:ℝ))
      exact isCompact_univ)
    have fit : U⊆e.target := by rw [et]; exact fun u F=>⟨br.trans_le F.1.1,F.2⟩
    have eq : e.source∩(fun q=>(e q).1) ⁻¹' Icc b a=e.symm '' U := by
      ext q
      constructor
      · intro H
        exact ⟨e q,⟨H.2,mem_univ _⟩,e.left_inv H.1⟩
      · rintro ⟨u,Uu,rfl⟩
        refine ⟨e.map_target (fit Uu),?_⟩
        change (e (e.symm u)).1∈Icc b a
        rw [e.right_inv (fit Uu)]
        exact Uu.1
    rw [eq]
    exact cap.image_of_continuousOn (e.symm.continuousOn.mono fit)
  let C : ActualGraphNativeLogClockCollars Q (Option I) :=
    { room := room,depth := depth,start := start
      continuousDepth := by
        intro i
        cases i with
        | none => exact e.continuousOn.fst
        | some i => exact R.continuousDepth (some i)
      separate := by
        intro i j ne
        cases i <;> cases j
        · exact (ne rfl).elim
        · exact (R.separate _ _ ne).mono_left loc
        · exact (R.separate _ _ ne).mono_right loc
        · exact R.separate _ _ ne
      closedHigh := by
        intro i a A
        cases i with
        | none => exact (late a (br.trans_le A)).1
        | some i => exact R.closedHigh (some i) a A
      compactSlab := by
        intro i a A
        cases i with
        | none => exact slab a
        | some i => exact R.compactSlab (some i) a A
      initialComplement := by
        have eq : (⋃ i, (room i : Set Q)∩(depth i) ⁻¹' Ioi (start i))=
            {q:Q | q∈e.source ∧ b<(e q).1}∪J := by
          ext x
          constructor
          · intro X
            obtain ⟨i,X⟩ := mem_iUnion.mp X
            cases i with
            | none => exact Or.inl X
            | some i => exact Or.inr (mem_iUnion.mpr ⟨i,X⟩)
          · rintro (X|X)
            · exact mem_iUnion.mpr ⟨none,X⟩
            · obtain ⟨i,X⟩ := mem_iUnion.mp X
              exact mem_iUnion.mpr ⟨some i,X⟩
        rw [eq]
        exact (late b br).2 J Jo rawLate }
  have sub : (C.above none (C.start none) : Set Q)⊆{q:Q|q∈k.source∧T<‖k q‖} := by
    intro q qV
    have eQ:q∈e.source:=qV.1
    have l : b<(e q).1:=qV.2
    have eq:= (eR q eQ).1
    have h : Real.log T<Real.log ‖k q‖:=eq ▸ logT.trans l
    rw [eSource] at eQ
    exact ⟨eQ.1,(Real.log_lt_log_iff Tp (bp.trans eQ.2)).mp h⟩
  have nd(q:Q)(h:q∈C.above none (C.start none)):
      Real.log ‖k q‖=C.depth none q := (eR q h.1).1.symm
  have sat : c30rTod5ActualPhysicalSaturation D (C.above none (C.start none)) ⊆
      c30rTod5ActualPhysicalSaturation D {q:Q|q∈k.source∧T<‖k q‖} := by
    rintro _ ⟨p,P,rfl⟩
    exact ⟨p,sub P,rfl⟩
  let A : C30RTod5ActualDeepEndClock D (C.above none (C.start none)) (C.depth none) :=
    {t:=clock.t,ell:=clock.ell,tS:=clock.tS.mono sat,ellS:=clock.ellS.mono sat
     readEll:=fun p P=>(clock.readEll p (sub P)).trans (nd _ P)
     affine:=fun p P=>clock.affine p (sub P),future:=fun p P=>clock.future p (sat P)
     c:=clock.c,k:=clock.k,cp:=clock.cp,kp:=clock.kp,frame:=fun p P=>clock.frame p (sat P)}
  refine ⟨B,k,e,C,A,eqClock,?_,bp,et,br,rfl,rfl,loc,eS,eI,eR,eW,⟨R₀,RB,rP,rD,kt,eSource,ks,ki,cut⟩,fun i=>⟨rfl,rfl,rfl⟩⟩
  intro a
  let Y:=max T (Real.exp a)
  refine ⟨Y,?_⟩
  intro y yl
  have ty : T<‖y‖ := (le_max_left _ _).trans_lt yl
  have by' : B<‖y‖ := BT.trans ty
  have yk : y∈k.target := by rw [kt];exact RB.trans by'
  let q:=k.symm y
  let p:=D.product (0,q)
  have E : q∈e.source := by
    rw [eSource]
    exact ⟨k.map_target yk,by change B<‖k (k.symm y)‖;rwa [k.right_inv yk]⟩
  refine ⟨p,(aff y ty).1,?_,(aff y ty).2⟩
  rw [show D.product.symm p=(0,q) from D.product.symm_apply_apply _]
  refine ⟨E,?_⟩
  change a<(e q).1
  rw [(eR q E).1,show k q=y from k.right_inv yk]
  exact (Real.lt_log_iff_exp_lt (bp.trans by')).mpr ((le_max_right _ _).trans_lt yl)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_original_harmonic_far_writer_and_true_affine_clock_join_the_same_counted_inner_rooms_while_keeping_its_actual_cartesian_chart_domains
