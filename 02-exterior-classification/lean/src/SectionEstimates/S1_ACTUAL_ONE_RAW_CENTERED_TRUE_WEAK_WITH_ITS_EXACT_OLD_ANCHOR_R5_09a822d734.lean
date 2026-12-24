import TOD4_TOD5_S1_ACTUAL_EACH_CENTERED_TRUE_WEAK_CHART_PAYS_THE_SHORT_GRAPH_SECTION_AND_CANONICAL_SUPPORT_BEFORE_FINITE_GLUING_R3
import TOD4_TOD5_S1_ACTUAL_THE_RAW_PHYSICAL_COPY_TURNS_GENUINE_LOCAL_WEAK_CONTACTS_INTO_CANONICAL_SUPPORT_FOR_THE_SHORT_SECTION_R4
import TOD4_TOD5_S1_ACTUAL_THE_SAME_ORIGINAL_NATIVE_WEAK_CHART_IS_A_STRUCTURED_SHORT_ROOM_AND_RETURNS_ANY_OTHER_RETAINED_OLD_ANCHOR_R5

namespace EMClassification
open Set Function Filter Topology Metric Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 6000000 in
/-- A raw, centred physical weak height and its genuine short
screen supply one structured contact room. The room retains its
actual old centre, the canonical label support, and the physical
inverse through every closed contact. It reads any further old
anchor only at that label's actual clock. -/
theorem ClassificationInput.actualS1_one_raw_centered_weak_height_gives_one_structured_canonical_contact_room_over_the_very_same_short_quotient
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (sides : ActualS1RetainedOriginalSides H x.val)
    (K C K' : Set (ActualS1OriginalLabel H)) (CK : C⊆interior K)
    (f : K→M) (FE : IsClosedEmbedding f)
    (Q : Set M) (Qo : IsOpen Q) (CQ : f '' (Subtype.val ⁻¹' C)⊆Q)
    (π : M→M) (back : ∀ z : K,f z∈Q→π (f z)=z.val.point)
    (f' : K'→Q)
    (support : f' '' (Subtype.val ⁻¹' (actualS1OriginalLabelledWeakSupport H x.val sides))=
      (Subtype.val : Q→M) ⁻¹' (f '' (Subtype.val ⁻¹' (actualS1OriginalLabelledWeakSupport H x.val sides))))
    (D₀ : Set M) (DE : D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : ActualS1OriginalLabel H | z.point∈H.outside})))
    (V : (y : M)→TVec y) (τ : Q→ℝ)
    (U : Set Q) (Uo : IsOpen U) (φ : ℝ×Q→Q) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (k : K) (kC : k.val∈C) (kQ : f k∈Q) (kU : (⟨f k,kQ⟩ : Q)∈U)
    (G : ActualS1LargeExactClockRectangle (Y:=SpaceModel) ((Subtype.val : Q→M) ⁻¹' D₀) τ)
    (N : ActualS1PhysicalTemporalNativeRoom (π∘(Subtype.val : Q→M)) τ V)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel) (y : SpaceModel)
    (yV : y∈G.V) (a : ℝ) (centre : G.F (a,y)=⟨f k,kQ⟩)
    (buf : Icc (a-r) (a+r)⊆Ioo (G.a-2*G.d) (G.a+2*G.d))
    (loS : ContDiffOn ℝ ∞ G.lo G.V) (hiS : ContDiffOn ℝ ∞ G.hi G.V)
    (simple : ∀ w∈G.V,G.lo w=G.hi w→fderiv ℝ (G.hi-G.lo) w≠0)
    (reads : ∀ z∈G.F.source,z∈F.source∧ContDiffAt ℝ ∞ F z∧
      F z=(extChartAt STModel N.p) (π (G.F z).val)∧N.readsArc (fun t=>G.F (t,z.2)) z.1∧
      π (G.F z).val∈(extChartAt STModel N.p).source∧
      ∃ v,HasDerivAt (fun t=>F (t,z.2)) v z.1∧
        ChartTimelike (coordTensor H.g N.p) (writtenTime H.timeDirection N.p) (F z) v) :
    let P := π∘(Subtype.val : Q→M)
    let E := (Subtype.val : Q→M) ⁻¹' D₀
    let T := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient T := Quotient.mk T
    let D := p '' (Subtype.val ⁻¹' E)
    let Past := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
    let Fut := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
    let u₀ : U := ⟨⟨f k,kQ⟩,kU⟩
    ∀ (W₁ W : Set SpaceModel) (_Wo : IsOpen W) (_yW : y∈W) (_WW : W⊆W₁) (_WV : W₁⊆G.V)
      (e : OpenPartialHomeomorph (Quotient T) SpaceModel) (base : ∀ z∈W₁,G.F (a,z)∈U)
      (R : ActualS1ExactVisibleNativeRectangle ((fun q : SpaceModel×ℝ=>G.F (q.2,q.1)) ⁻¹' E)
        {q | (q.2,q.1)∈G.F.source∧q.2∈Ioo (a-r) (a+r)∧G.F (q.2,q.1)∈U} y a),
      e.target=W₁→
      (∀ z (Z : z∈W₁),e.symm z=p ⟨G.F (a,z),base z Z⟩)→
      (∀ z∈W,(e.symm z∈D↔R.lo z<R.hi z)∧(e.symm z∈closure D↔R.lo z≤R.hi z))→
      (∀ z∈ball y R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),φ (t-a,G.F (a,z))=G.F (t,z))→
      (∀ z∈ball y R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),∀ s∈Ioo (a-R.ρ) (a+R.ρ),t<s →
        Chronological H.g H.timeDirection (P (G.F (t,z))) (P (G.F (s,z))))→
      let Y : Set SpaceModel := {z | z∈ball y R.r∧R.lo z≤R.hi z}
      ∀ (v : Y) (h : Y→ℝ),v.val=y→h v=a→Continuous h→
      (∀ z : Y,h z∈Icc (R.lo z.val) (R.hi z.val)∧
        ∀ t∈Ioo (R.lo z.val) (R.hi z.val),G.F (t,z.val)∈E∧
          ∃ b : H.outside,b.val=P (G.F (t,z.val))∧
            (b∈H.cutComponent x.val↔h z=t)∧(t<h z→b∈sides.past)∧(h z<t→b∈sides.future))→
      IsOpenQuotientMap p →
      ∃ room : ActualS1ShortClosedWeakRoom U φ r A τ id D Past Fut E,
        room.O⊆e.source∧p u₀∈room.O∧a∈room.J∧
        MapsTo (Subtype.val∘room.γ) (D∩room.O) (f' '' (Subtype.val ⁻¹' (actualS1OriginalLabelledWeakSupport H x.val sides)))∧
        (∀ q∈closure D∩room.O,∃ d : OpenPartialHomeomorph Q M,(room.γ q).val∈d.source∧EqOn P d d.source)∧
        ∀ (u : U) (l : ActualS1OriginalLabel H),
          u.val∈closure E→P u.val=l.point→l∈closure (H.otherEndActualSeparatedOriginalCut x.val)→
          p u∈room.O→τ u.val∈room.J→ room.h (p u)=τ u.val := by
  intro P E T p D Past Fut u₀ W₁ W Wo yW WW WV e base R eT rep vis move comp Y v h vy ha hc hh op
  have yY : y∈Y := vy ▸ v.property
  have va : h ⟨y,yY⟩=a := (congrArg h (Subtype.ext vy.symm)).trans ha
  have can := H.actualS1_same_raw_copied_weak_height_pays_canonical_contact_support_for_the_original_short_section
    x sides K C CK f FE Q Qo CQ π back D₀ DE k kC kQ G.F y a U r R centre yY h hc va
    (fun z=>(hh z).1) (fun z t Tt=>(hh z).2 t Tt) comp
  have can' : ∀ᶠ z in 𝓝 v,R.lo z.val<R.hi z.val→G.F (h z,z.val)∈
      f' '' (Subtype.val ⁻¹' (actualS1OriginalLabelledWeakSupport H x.val sides)) := by
    have eq : (⟨y,yY⟩ : Y)=v := Subtype.ext vy.symm
    rw [eq] at can
    exact can.mono (fun z Z gap=>by rw [support]; exact Z gap)
  let q : Q := G.F (G.a,y)
  have qγ : q∈G.F '' (Ioo (G.a-G.d) (G.a+G.d) ×ˢ G.V) :=
    ⟨(G.a,y),⟨⟨by linarith only [G.d0],by linarith only [G.d0]⟩,yV⟩,rfl⟩
  let G' : ActualS1TrueFirstCatalogueEntry H P τ V E q :=
    ⟨G,N,F,qγ,loS,hiS,simple,reads⟩
  let C' := actualS1OriginalLabelledWeakSupport H x.val sides
  obtain ⟨Z,β,γ,_,yZ,ZW,ZR,βE,eβ,γC,γread,γpos,γinv,γh⟩ :=
    actualS1_centered_true_native_weak_chart_delivers_one_open_local_section_with_true_support_and_original_inverse
      H P τ V E q G' U Uo φ r a A clk y buf K' C' f' R move v h vy ha hc can' W₁ W e base
      Wo yW WW WV rep vis op
  have ZE : Z⊆e.target := by rw [eT]; exact ZW.trans WW
  have repr (z : Z) : ∃ B : G.F (a,z.val)∈U,p ⟨G.F (a,z.val),B⟩=β z :=
    ⟨base z.val (WW (ZW z.property)),((eβ z).trans (rep z.val (WW (ZW z.property)))).symm⟩
  have signs (z : Y) (t : ℝ) (Tt : t∈Ioo (R.lo z.val) (R.hi z.val)) :
      ∃ b : H.outside,b.val=P (G.F (t,z.val))∧(t<h z→b∈sides.past)∧(h z<t→b∈sides.future) := by
    obtain ⟨_,b,B,_,L,U'⟩ := (hh z).2 t Tt
    exact ⟨b,B,L,U'⟩
  obtain ⟨room,roomO,roomJ,roomγ,anchor⟩ :=
    H.actualS1_one_original_native_weak_section_forms_its_structured_short_room_and_reads_every_receiving_old_clock
      x sides P U E Uo φ r A τ clk G.F G.clk y a R move comp op.continuous h hc
      (fun z=>(hh z).1) signs Z e β γ ZR ZE βE eβ repr
      (fun z=>by rw [eβ]; exact vis z.val (ZW z.property)) γC γread γh
  have src : room.O⊆e.source := by
    rw [roomO]
    rintro _ ⟨z,rfl⟩
    rw [eβ]
    exact e.map_target (ZE z.property)
  have mid : p u₀∈room.O := by
    rw [roomO]
    let z : Z := ⟨y,yZ⟩
    obtain ⟨B,Eq⟩ := repr z
    refine ⟨z,Eq.symm.trans ?_⟩
    exact congrArg p (Subtype.ext centre)
  have aj : a∈room.J := by
    rw [roomJ]
    exact ⟨by linarith only [R.ρ_pos],by linarith only [R.ρ_pos]⟩
  refine ⟨room,src,mid,aj,?_,?_,anchor⟩
  · rw [roomγ,roomO]
    exact γpos
  · rw [roomγ,roomO]
    exact γinv

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_one_raw_centered_weak_height_gives_one_structured_canonical_contact_room_over_the_very_same_short_quotient
