import TOD4_TOD5_S1_ACTUAL_THE_SAME_GENUINE_GAMMA_CORE_YIELDS_ITS_ACTUAL_CLOSED_BAND_AND_EVERY_VISIBLE_PHYSICAL_LIMIT_R4
import TOD4_TOD5_S1_ACTUAL_THE_CONSTRUCTED_COMPACT_WEAK_GRAPH_READS_BOTH_ITS_REAL_CLOCKS_AS_SINGLE_CONTINUOUS_HEIGHT_SCALARS_R4
import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_COMPACT_WEAK_HEIGHT_HAS_A_COMMON_BAND_INSIDE_ONE_OF_ITS_TRUE_LARGER_ROOMS
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SHORT_FLOW_CLASS_AND_ITS_CLOCK_RECOVER_THE_SAME_RETAINED_OLD_ANCHOR_IN_EVERY_RECEIVING_RECTANGLE

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section

/-- A true weak transverse chart reconstructs any copied
point of the same class at its old clock, not just the point
chosen when that transverse chart was centered. -/
private theorem actualS1_its_actual_weak_room_reads_the_original_copied_point_at_its_true_short_class
    {X : Type*} [TopologicalSpace X]
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))) (P F E : Set X)
    (W : ActualS1ShortClosedWeakRoom U φ r A τ id D P F E) :
    let p := Quotient.mk (actualS1ShortLocalFlowSetoid U φ r A)
    ∀ (z : U) (y : Quotient (actualS1ShortLocalFlowSetoid U φ r A)),
      (p z=y) → y∈W.O → τ z.val∈W.J → W.f (τ z.val) y=z.val := by
  intro p z y Y O J
  obtain ⟨B,Pb⟩ := W.repr y O
  let b : U := ⟨W.f W.a y,B⟩
  obtain ⟨Z,rt,S,move⟩ := W.motion y O (τ z.val) J
  let w : U := ⟨W.f (τ z.val) y,Z⟩
  have common : p b=p w := Quotient.sound
    (show (actualS1ShortLocalFlowSetoid U φ r A).r b w from ⟨τ z.val-W.a,S,move⟩)
  have pb : p b=y := Pb
  have pair : (p w,τ w.val)=(p z,τ z.val) :=
    Prod.ext (common.symm.trans (pb.trans Y.symm)) rt
  exact congrArg Subtype.val
    (actualS1_true_short_class_and_clock_separate_the_labelled_source U φ r A τ clk pair)

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
set_option maxHeartbeats 26000000 in
/-- The compact band belonging to the original Gamma carries
the genuine old-side clocks, one physical writer and its exact
smooth inverse at every event of the band. At zero clock its
visible event is *the selected original component*, by the
retained separated label, not by choosing a representative
of its ambient projection. No global extension of the old
height to a base outside the chosen visible compact graph is
used. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_same_compact_gamma_band_reads_its_original_DOC_signs_and_each_true_native_inverse
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let G := B.catalogue.data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let τ := B.catalogue.data.τ
    let OldP := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
    let OldF := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
    let Y : Set (Quotient T) := G.W∩closure D
    let h := fun y : Y=>τ (G.Γ y).val
    ∀ (L : Set (Quotient T)),IsCompact L→L⊆G.W→
      ∃ ρ>0,∀ y : Y,y.val∈L→
        ∃ (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
          (W : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T τ id D OldP OldF E)
          (N : Set (Quotient T))
          (R : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T τ E OldP OldF D e W),
          IsOpen N∧y.val∈N∧N⊆W.O∧W.O⊆e.source∧
          (∀ q : Y,q.val∈N→h q=W.h q.val)∧
          Icc (h y-ρ) (h y+ρ)⊆W.J∧
          ∀ z : G.U,p z=y.val→|τ z.val-h y|≤ρ→
            let q := (τ z.val,e y.val)
            let F := R.F
            let a := extChartAt STModel R.m
            q∈W.J×ˢR.Z∧q∈F.source∧P z.val∈a.source∧F q=a (P z.val)∧
            F.symm (a (P z.val))=q∧ContDiffAt ℝ ∞ F.symm (a (P z.val))∧
            (z.val∈E↔y.val∈D∧q.1∈Ioo (R.lo q.2) (R.hi q.2))∧
            ∀ (Z : z.val∈E),
              let physical : H.outside := ⟨P z.val,B.outside Z⟩
              ((τ z.val-h y<0)↔physical∈sides.past) ∧
              ((0<τ z.val-h y)↔physical∈sides.future) ∧
              ((τ z.val=h y)↔physical∈H.cutComponent x.val) := by
  classical
  intro G T p P E D τ OldP OldF Y h L LC LW
  let I : Set G.Q := Subtype.val ⁻¹' (G.f '' (Subtype.val ⁻¹' C))
  obtain ⟨e,_,data⟩ := B.catalogue.atlas
  have rooms (q : Y) : ∃ (i : I)
      (W : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T τ id D OldP OldF E)
      (N : Set (Quotient T))
      (R : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T τ E OldP OldF D (e i) W),
        IsOpen N∧q.val∈N∧N⊆W.O∧W.O⊆(e i).source∧
        (∀ y : Y,y.val∈N→h y=W.h y.val) ∧
        ∀ z∈W.J×ˢR.Z,ContDiffAt ℝ ∞ R.F.symm (R.F z) := by
    obtain ⟨i,W,N,No,qN,NW,WE,⟨R,ri⟩,same⟩ := data q
    refine ⟨i,W,N,R,No,qN,NW,WE,?_,ri⟩
    intro y YN
    have WY : y.val∈closure D∩W.O := ⟨y.property.2,NW YN⟩
    change τ (G.Γ y).val=W.h y.val
    rw [same y YN,(W.contact _ WY).1]
    exact (W.motion _ WY.2 _ (R.heightInClock _ WY)).2.1
  choose i W N R received using rooms
  let K := L∩closure D
  let j (q : K) : Y := ⟨q.val,⟨LW q.property.1,q.property.2⟩⟩
  have jC : Continuous j := continuous_subtype_val.subtype_mk _
  have hC : Continuous h := B.catalogue.data.actual_old_clock_reads_one_continuous_height_on_the_same_closed_visible_base
  obtain ⟨ρ,ρ₀,time⟩ :=
    actualS1_true_compact_weak_height_has_one_common_thin_band_inside_its_actual_larger_time_rooms
      K (LC.inter_right isClosed_closure) (h∘j) (hC.comp jC) (fun q=>N q) (fun q=>(W q).J)
      (fun q=>(received q).1) (fun q=>(W q).Jo) (fun q=>by
        have Rq := received (j q)
        have Wq := Rq.2.2.1 Rq.2.1
        refine ⟨j q,Rq.2.1,?_⟩
        change h (j q)∈(W (j q)).J
        rw [Rq.2.2.2.2.1 (j q) Rq.2.1]
        exact (R (j q)).heightInClock _ ⟨q.property.2,Wq⟩)
  refine ⟨ρ,ρ₀,?_⟩
  intro y yL
  let k : K := ⟨y.val,yL,y.property.2⟩
  obtain ⟨i₀,yN,clock⟩ := time k
  have jy : j k=y := Subtype.ext rfl
  change y.val∈N i₀ at yN
  have clock' : Icc (h y-ρ) (h y+ρ)⊆(W i₀).J := by
    change Icc (h (j k)-ρ) (h (j k)+ρ)⊆(W i₀).J at clock
    rwa [jy] at clock
  rcases received i₀ with ⟨No,_,NW,We,old,invSmooth⟩
  refine ⟨e (i i₀),W i₀,N i₀,R i₀,No,yN,NW,We,old,clock',?_⟩
  intro z zy dt
  let t := τ z.val
  let Wy := W i₀
  let Ry := R i₀
  let ey := e (i i₀)
  let q := (t,ey y.val)
  let F := Ry.F
  let a := extChartAt STModel Ry.m
  change |t-h y|≤ρ at dt
  have tJ : t∈Wy.J := by
    apply clock'
    obtain ⟨lo,hi⟩ := abs_le.mp dt
    exact ⟨by linarith only [lo],by linarith only [hi]⟩
  have yO : y.val∈Wy.O := NW yN
  have oldEq : h y=Wy.h y.val := old y yN
  have yZ : ey y.val∈Ry.Z := by
    obtain ⟨u,U,eu⟩ : y.val∈ey.symm '' Ry.Z := Ry.Oread ▸ yO
    rw [←eu,ey.right_inv (Ry.ZE U)]
    exact U
  have eyinv : ey.symm (ey y.val)=y.val := ey.left_inv (We yO)
  have nativeQ : q∈Wy.J×ˢRy.Z := ⟨tJ,yZ⟩
  have ret : Wy.f t y.val=z.val :=
    actualS1_its_actual_weak_room_reads_the_original_copied_point_at_its_true_short_class
      G.U G.φ G.r G.T τ B.catalogue.data.τ_read D OldP OldF E Wy z y.val zy yO tJ
  obtain ⟨QF,_,Fdef,asrc,_⟩ := Ry.native q nativeQ
  change F q=a (P (Wy.f t (ey.symm (ey y.val)))) at Fdef
  rw [eyinv,ret] at Fdef
  change P (Wy.f t (ey.symm (ey y.val)))∈a.source at asrc
  rw [eyinv,ret] at asrc
  have vis : z.val∈E↔y.val∈D∧q.1∈Ioo (Ry.lo q.2) (Ry.hi q.2) := by
    have e₀ : Wy.lo y.val=Ry.lo q.2 := (Ry.ends y.val).1
    have e₁ : Wy.hi y.val=Ry.hi q.2 := (Ry.ends y.val).2
    constructor
    · intro Z
      have yD : y.val∈D := ⟨z,Z,zy⟩
      have gap := ((Wy.positive _ ⟨yD,yO⟩).2.1 t tJ).mpr (ret.symm ▸ Z)
      rw [e₀,e₁] at gap
      exact ⟨yD,gap⟩
    · rintro ⟨yD,gap⟩
      rw [←e₀,←e₁] at gap
      exact ret ▸ ((Wy.positive _ ⟨yD,yO⟩).2.1 t tJ).mp gap
  have sq : F.symm (a (P z.val))=q := by rw [←Fdef]; exact F.left_inv QF
  refine ⟨nativeQ,QF,asrc,Fdef,sq,Fdef ▸ invSmooth q nativeQ,vis,?_⟩
  intro Z
  let actual : H.outside := ⟨P z.val,B.outside Z⟩
  obtain ⟨yD,gap⟩ := vis.mp Z
  have gap' : t∈Ioo (Wy.lo y.val) (Wy.hi y.val) := by
    rw [(Ry.ends y.val).1,(Ry.ends y.val).2]
    exact gap
  have pay := Wy.positive y.val ⟨yD,yO⟩
  have minus (L : t<h y) : actual∈sides.past := by
    have M : z.val∈OldP := ret ▸ pay.2.2.2.1 t gap' (oldEq ▸ L)
    obtain ⟨u,U,up⟩ := M
    exact (show u=actual from Subtype.ext up) ▸ U
  have plus (L : h y<t) : actual∈sides.future := by
    have M : z.val∈OldF := ret ▸ pay.2.2.2.2 t gap' (oldEq ▸ L)
    obtain ⟨u,U,up⟩ := M
    exact (show u=actual from Subtype.ext up) ▸ U
  have zero (Zt : t=h y) : actual∈H.cutComponent x.val := by
    have zz : z=G.Γ y := actualS1_true_short_class_and_clock_separate_the_labelled_source
      G.U G.φ G.r G.T τ B.catalogue.data.τ_read (Prod.ext (zy.trans (G.Γp y).symm) Zt)
    obtain ⟨l,eq⟩ : G.Γ y∈range G.i := G.labelGraph.symm ▸ mem_range_self y
    have pl : P z.val=l.val.point := by
      rw [zz,←eq]
      exact G.trueProjection l
    let pActual : H.outside := ⟨l.val.point,pl ▸ B.outside Z⟩
    have inCut : pActual∈ H.cutComponent x.val :=
      H.actualS1_labelled_weak_support_reads_the_old_cut_in_the_actual_exterior x.val x.property sides
        l.val (G.labelSupport l.property) pActual.property
    exact (show pActual=actual from Subtype.ext pl.symm) ▸ inCut
  change ((t-h y<0)↔actual∈sides.past)∧((0<t-h y)↔actual∈sides.future)∧
    ((t=h y)↔actual∈H.cutComponent x.val)
  rcases lt_trichotomy t (h y) with lt|eq|gt
  · have m := minus lt
    have nf := fun pp : actual∈sides.future=>Set.disjoint_left.mp sides.disjoint m pp
    have nc := fun pp : actual∈H.cutComponent x.val=>Set.disjoint_left.mp sides.past_cut m pp
    exact ⟨iff_of_true (sub_neg.mpr lt) m,iff_of_false (not_lt.mpr (sub_nonpos.mpr lt.le)) nf,
      iff_of_false lt.ne nc⟩
  · have c := zero eq
    have np := fun pp : actual∈sides.past=>Set.disjoint_left.mp sides.past_cut pp c
    have nf := fun pp : actual∈sides.future=>Set.disjoint_left.mp sides.future_cut pp c
    exact ⟨iff_of_false (by rw [eq,sub_self]; exact lt_irrefl _) np,
      iff_of_false (by rw [eq,sub_self]; exact lt_irrefl _) nf,iff_of_true eq c⟩
  · have f := plus gt
    have np := fun pp : actual∈sides.past=>Set.disjoint_left.mp sides.disjoint pp f
    have nc := fun pp : actual∈H.cutComponent x.val=>Set.disjoint_left.mp sides.future_cut f pp
    exact ⟨iff_of_false (not_lt.mpr (sub_nonneg.mpr gt.le)) np,iff_of_true (sub_pos.mpr gt) f,
      iff_of_false gt.ne.symm nc⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_same_compact_gamma_band_reads_its_original_DOC_signs_and_each_true_native_inverse
