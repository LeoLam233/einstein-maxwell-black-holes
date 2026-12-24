import TOD4_TOD5_S1_ACTUAL_ONE_ORIGINAL_LARGE_CLOCK_RECTANGLE_KEEPS_REAL_SHORT_SOURCE_MOVES_ALONG_WITH_BOTH_VISIBLE_SCREEN_READS_R4
import TOD4_TOD5_S1_ACTUAL_ONE_LARGE_NATIVE_CATALOGUE_ENTRY_BUILDS_THE_CONTINUOUS_WEAK_HEIGHT_IN_ANY_TRUE_BUFFER_AROUND_EACH_RECEIVING_OLD_LABEL_R3
import TOD4_TOD5_S1_ACTUAL_THE_CLIPPED_WEAK_HEIGHT_SCREEN_READS_THE_SAME_CLOSED_VISIBLE_SHORT_QUOTIENT_AT_EVERY_NATURAL_EDGE
import TOD4_TOD5_S1_ACTUAL_THE_SMALL_NATIVE_WEAK_RECTANGLE_PAYS_ITS_CHRONOLOGY_AND_OLD_ANCHOR_IN_THE_SAME_SHORT_TIME_BUFFER_R2

namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 5900000 in
/-- Construct one actual continuous weak-height chart *on the same
short quotient*, at the original clock of a retained old label.
This pays its own genuine closed-visible screen, uniform local
chronological comparison of heights, and its centered old value.
No new chamber or independently selected branch is used. -/
theorem ClassificationInput.actualS1_same_long_flow_and_short_chart_construct_its_own_true_weak_height_centered_on_the_retained_old_label
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val)
    (k : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (K : k∈closure (H.otherEndActualSeparatedOriginalCut x.val))
    (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (z : M)→TVec z)
    (B : Set X) (b : ℝ) (b₀ : 0<b) (Φ : X×ℝ→X) (LC : ContinuousOn Φ (B×ˢIcc (-b) b))
    (zero : ∀ x∈B,Φ (x,0)=x)
    (native : ∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom π τ V,
      ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t)
    (order : ∀ x∈B,∀ t∈Icc (-b) b,0<t→Chronological H.g H.timeDirection (π x) (π (Φ (x,t))))
    (U D : Set X) (Uo : IsOpen U) (UB : U⊆B) (r : ℝ) (rB : 2*r≤b)
    (A : ActualS1ShortLocalFlowData U (fun p : ℝ×X=>Φ (p.2,p.1)) r)
    (clock : ∀ x∈U,∀ t∈Icc (-r) r,τ (Φ (x,t))=τ x+t)
    (DX : MapsTo π D H.outside)
    (x₀ : X) (G : ActualS1TrueFirstCatalogueEntry H π τ V D x₀)
    (a : ℝ) (y₀ : SpaceModel) (Y₀ : y₀∈G.box.V)
    (X₀ : G.box.F (a,y₀)∈U∩closure D) (read : π (G.box.F (a,y₀))=k.point)
    (buf : Icc (a-r) (a+r)⊆Ioo (G.box.a-2*G.box.d) (G.box.a+2*G.box.d)) :
    let T := actualS1ShortLocalFlowSetoid U (fun p : ℝ×X=>Φ (p.2,p.1)) r A
    let p : U→Quotient T := Quotient.mk T
    let Vopen := p '' (Subtype.val ⁻¹' D)
    let D' := (fun q : SpaceModel×ℝ=>G.box.F (q.2,q.1)) ⁻¹' D
    let C' : Set (SpaceModel×ℝ) := {q | (q.2,q.1)∈G.box.F.source∧
      q.2∈Ioo (a-r) (a+r)∧G.box.F (q.2,q.1)∈U}
    IsOpenQuotientMap p →
    ∃ (W₁ W : Set SpaceModel),IsOpen W₁∧IsOpen W∧y₀∈W∧W⊆W₁∧W₁⊆G.box.V ∧
      ∃ (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
        (base : ∀ y∈W₁,G.box.F (a,y)∈U)
        (R : ActualS1ExactVisibleNativeRectangle D' C' y₀ a),
        e.target=W₁∧IsOpenEmbedding (fun y : W₁=>e.symm y.val)∧
        (∀ y (Y : y∈W₁),e.symm y=p ⟨G.box.F (a,y),base y Y⟩)∧
        (∀ y∈W,(e.symm y∈Vopen↔R.lo y<R.hi y)∧(e.symm y∈closure Vopen↔R.lo y≤R.hi y))∧
        (∀ y∈ball y₀ R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),Φ (G.box.F (a,y),t-a)=G.box.F (t,y)) ∧
        (∀ y∈ball y₀ R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),∀ s∈Ioo (a-R.ρ) (a+R.ρ),t<s →
          Chronological H.g H.timeDirection (π (G.box.F (t,y))) (π (G.box.F (s,y))))∧
        let Y : Set SpaceModel := {y | y∈ball y₀ R.r∧R.lo y≤R.hi y}
        ∃ (y : Y) (h : Y→ℝ),y.val=y₀∧h y=a∧Continuous h∧∀ z : Y,
          h z∈Icc (R.lo z.val) (R.hi z.val) ∧
          ∀ t∈Ioo (R.lo z.val) (R.hi z.val),G.box.F (t,z.val)∈D∧
            ∃ v : H.outside,v.val=π (G.box.F (t,z.val)) ∧
              (v∈H.cutComponent x.val↔h z=t)∧(t<h z→v∈S₀.past)∧(h z<t→v∈S₀.future) := by
  intro T p Vopen D' C' OP
  let F := G.box
  have rb : r≤b := by linarith only [A.positive,rB]
  let P := Ioo (F.a-2*F.d) (F.a+2*F.d)
  have aP : a∈P := buf ⟨by linarith only [A.positive],by linarith only [A.positive]⟩
  have ode (t : ℝ) (T : t∈P) (y : SpaceModel) (Y : y∈F.V) :
      G.N.readsArc (fun s=>F.F (s,y)) t := (G.reads (t,y) (F.src ⟨T,Y⟩)).2.2.2.1
  obtain ⟨J,W₁,W₂,Jo,AJ,JR,JP,JW,Wo,W₂o,Y₂,W₂W,WV,base,e,eT,eO,move,erep,exactV⟩ :=
    H.actualS1_same_large_native_product_keeps_genuine_short_source_rectangle_moves_and_both_exact_visible_screens
      π πC τ V B b b₀ Φ LC zero native order U D Uo UB r rb A clock F G.N a y₀ Y₀ X₀
      buf G.loSmooth G.hiSmooth G.simple ode OP
  have Fcl : a∈Icc (F.lo y₀) (F.hi y₀) :=
    actualS1_same_selected_exterior_closure_in_a_true_temporal_product_reads_its_closed_visible_interval
      F.F D P F.V isOpen_Ioo F.Vo F.src F.lo F.hi F.lc F.hc F.rectangle a y₀ aP Y₀ X₀.2
  let J₂ : Set (SpaceModel×ℝ) := W₂×ˢJ
  have J₀ : J₂∈𝓝 (y₀,a) := (W₂o.prod Jo).mem_nhds ⟨Y₂,AJ⟩
  obtain ⟨R₀,Rclock,⟨W₀,W₀o,YW₀,W₀V,PG⟩,h,hC,hread⟩ :=
    H.actualS1_native_catalogue_entry_constructs_a_true_local_weak_height_at_each_own_receiving_old_anchor
      x S₀ π τ V D DX x₀ G a y₀ Y₀ aP Fcl J₂ J₀
  have B₁ (q : SpaceModel×ℝ) (Q : q∈ball y₀ R₀.r×ˢIoo (a-R₀.ρ) (a+R₀.ρ)) :
      q.1∈W₂∧q.2∈J := (R₀.buffer Q).1
  let R : ActualS1ExactVisibleNativeRectangle D' C' y₀ a :=
    ⟨R₀.r,R₀.ρ,R₀.r_pos,R₀.ρ_pos,R₀.lo,R₀.hi,R₀.lowerFace,R₀.upperFace,
      fun q Q=>by
        have B := B₁ q Q
        exact ⟨F.src ⟨JP B.2,WV (W₂W B.1)⟩,JR B.2,JW ⟨B.2,W₂W B.1⟩⟩,
      R₀.lo_smooth,R₀.hi_smooth,R₀.lower,R₀.upper,R₀.low_mem,R₀.high_mem,R₀.exact_side,R₀.natural⟩
  let W := W₀∩W₂
  have WW : W⊆W₁ := inter_subset_right.trans W₂W
  have WWo : IsOpen W := W₀o.inter W₂o
  have WR : W⊆ball y₀ R.r := fun _ Q=>(W₀V Q.1).1
  have pr (z : W₁) (Z : z.val∈W) : e.symm z.val∈Vopen↔R.lo z.val<R.hi z.val :=
    (exactV z.val Z.2).1.trans (PG z.val Z.1).symm
  have closed (z : W₁) (Z : z.val∈W) : e.symm z.val∈closure Vopen↔R.lo z.val≤R.hi z.val :=
    actualS1_clipped_native_weak_rectangle_reads_its_exact_closed_visible_screen_in_the_unchanged_short_chart
      Vopen W₁ W WWo WW (fun z=>e.symm z.val) eO D' C' y₀ a R WR pr z Z
  have chronology :=
    (H.actualS1_same_native_catalogue_and_buffered_small_weak_rectangle_supply_all_true_chronology_in_the_actual_short_source
      π πC τ V B b b₀ Φ LC zero native order D x₀ G y₀ a r rB U UB R).2
  have motion (y : SpaceModel) (Y : y∈ball y₀ R.r) (t : ℝ) (T : t∈Ioo (a-R.ρ) (a+R.ρ)) :
      Φ (F.F (a,y),t-a)=F.F (t,y) := by
    obtain ⟨Y',T'⟩ := B₁ (y,t) ⟨Y,T⟩
    exact move t T' y (W₂W Y')
  refine ⟨W₁,W,Wo,WWo,⟨YW₀,Y₂⟩,WW,WV,e,base,R,eT,eO,erep,
    fun z Z=>⟨pr ⟨z,WW Z⟩ Z,closed ⟨z,WW Z⟩ Z⟩,motion,
    fun z Z t T s S h=>(chronology z Z t T s S h).2,?_⟩
  let y : {y | y∈ball y₀ R.r∧R.lo y≤R.hi y} :=
    ⟨y₀,mem_ball_self R.r_pos,Rclock.1.trans Rclock.2⟩
  have ha : h y=a :=
    H.actualS1_genuine_old_anchor_pins_the_actual_small_weak_height_before_canonical_support_is_checked
      x S₀ k K π F.F D C' y₀ a (h y) R read (hread y).1
      (fun t T=>by obtain ⟨_,v,V,_,P,F⟩ := (hread y).2 t T; exact ⟨v,V,P,F⟩)
      (fun t T s S h=>(chronology y₀ (mem_ball_self R.r_pos) t T s S h).2)
  exact ⟨y,h,rfl,ha,hC,hread⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_long_flow_and_short_chart_construct_its_own_true_weak_height_centered_on_the_retained_old_label
