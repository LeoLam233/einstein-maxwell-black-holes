import TOD4_TOD5_S1_ACTUAL_FROM_THE_C30R_MARKED_COMPACT_END_DECOMPOSITION_THE_ACTUAL_FIRST_CLOCK_IS_PAID_WITHOUT_ANY_ORBIT_ASSUMPTION_R2
import TOD4_TOD5_S1_ACTUAL_THE_STRUCTURED_FIRST_ATLAS_CATALOGUE_SELECTS_ONE_EXACT_WORKING_CLOCK_FOR_THE_ORIGINAL_COMPACT_OLD_LABELS_R4
import TOD4_TOD5_S1_ACTUAL_THE_RAW_NATIVE_LARGE_BOX_AND_SHORT_CLOCK_PRODUCE_THE_FULL_TRUE_SMOOTH_TRANSITION_INPUT_R5
import TOD4_TOD5_S1_ACTUAL_THE_SAME_REAL_SHORT_CHART_CONSTRUCTS_A_CLOSED_WEAK_HEIGHT_CENTERED_AT_ITS_ORIGINAL_OLD_LABEL_R2

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 6500000 in
/-- All retained labels of one genuine C30R radial truncation
have actual open transverse charts of one and the same Hausdorff
short-flow quotient. The larger native product, its two true
root functions, and the physical smooth projection all survive.
There is no independently assumed common visible base or
fixed preassigned clock width. -/
theorem ClassificationInput.actualS1_raw_c30r_retained_compact_labels_pay_every_centered_true_weak_height_on_their_one_native_short_base_with_the_same_smooth_width_observer_and_their_true_smooth_transverse_change_data
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior)
    (sides : ActualS1RetainedOriginalSides H x₀.val)
    (original : ∃ (c : Fin H.endCount→ℝ) (K : Set M),IsCompact K∧
      (∀ i,(H.finiteEnds i).R₀<c i)∧
      closure (range H.cut.inclusion)=K∪⋃ i,endTail (H.finiteEnds i).ι (c i)∧
      Disjoint K (⋃ i,endTail (H.finiteEnds i).ι (c i))) :
    let L := ActualS1OriginalLabel H
    let S₀ := H.otherEndActualSeparatedOriginalCut x₀.val
    ∃ R₀>H.R,∀ R≥R₀,
      let C := H.actualS1SelectedTruncatedOldClosure x₀ R
      IsCompact C∧C⊆closure S₀∧(closure S₀ \ S₀)⊆C∧
      ∃ (K : Set L) (f : K→M) (Q D₀ : Set M) (π : M→M) (V : (x : M)→TVec x),
        let P : Q→M := π∘Subtype.val
        let D : Set Q := Subtype.val ⁻¹' (f '' (Subtype.val ⁻¹' C))
        let E : Set Q := Subtype.val ⁻¹' D₀
        IsClosedEmbedding f∧C⊆interior K∧range f⊆H.outside∧IsOpen Q∧
        f '' (Subtype.val ⁻¹' C)⊆Q∧ContMDiffOn STModel STModel ∞ π Q∧
        IsOpen D₀∧D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩{x : L|x.point∈H.outside})) ∧
        MapsTo π D₀ H.outside ∧ (∀ x : K,f x∈Q→π (f x)=x.val.point) ∧
        (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)∧
        Nonempty (ActualS1FirstThickeningPhysicalWidth H Q π V)∧
        ∃ (τ : Q→ℝ) (B : Set Q) (b : ℝ) (Φ : Q×ℝ→Q),
          IsOpen B∧D⊆B∧0<b∧ContinuousOn Φ (B×ˢIcc (-b) b)∧
          (∀ x∈B,Φ (x,0)=x)∧ActualS1RestartVerticalGerm B b Φ∧
          (∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom P τ V,
            ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t)∧
          (∀ x∈B,∀ t∈Icc (-b) b,τ (Φ (x,t))=τ x+t ∧
            (t<0→Chronological H.g H.timeDirection (P (Φ (x,t))) (P x))∧
            (0<t→Chronological H.g H.timeDirection (P x) (P (Φ (x,t)))))∧
          ∃ (U : Set Q) (r : ℝ) (DU : D⊆U),
            let φ := fun p : ℝ×Q=>Φ (p.2,p.1)
            ∃ A : ActualS1ShortLocalFlowData U φ r,
              let T := actualS1ShortLocalFlowSetoid U φ r A
              let p : U→Quotient T := Quotient.mk T
              let Vopen := p '' (Subtype.val ⁻¹' E)
              IsOpen U∧IsOpenQuotientMap p∧T2Space (Quotient T) ∧
              IsClosedEmbedding (fun x : D=>p ⟨x.val,DU x.property⟩) ∧
              U⊆B∧3*r≤b∧(∀ x∈U,∀ t∈Icc (-r) r,τ (Φ (x,t))=τ x+t)∧
              ∀ x : D,∃ k : K,k.val∈C∧f k=x.val.val∧
                ∃ (G : ActualS1LargeExactClockRectangle (Y:=SpaceModel) E τ)
                (N : ActualS1PhysicalTemporalNativeRoom P τ V)
                (F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
                (y : SpaceModel),
                y∈G.V∧G.F (τ x.val,y)=x.val∧τ x.val∈Icc (G.lo y) (G.hi y)∧
                Icc (τ x.val-r) (τ x.val+r)⊆Ioo (G.a-2*G.d) (G.a+2*G.d)∧
                ContDiffOn ℝ ∞ G.lo G.V∧ContDiffOn ℝ ∞ G.hi G.V∧
                (∀ w∈G.V,G.lo w=G.hi w→fderiv ℝ (G.hi-G.lo) w≠0)∧
                (∀ z∈G.F.source,z∈F.source∧ContDiffAt ℝ ∞ F z∧
                  F z=(extChartAt STModel N.p) (P (G.F z)) ∧ N.readsArc (fun s=>G.F (s,z.2)) z.1 ∧
                  P (G.F z)∈(extChartAt STModel N.p).source ∧
                  ∃ v,HasDerivAt (fun t=>F (t,z.2)) v z.1 ∧
                    ChartTimelike (coordTensor H.g N.p) (writtenTime H.timeDirection N.p) (F z) v) ∧
                (∀ z∈G.F.source,ContDiffAt ℝ ∞ F.symm (F z)) ∧
                let a := τ x.val
                let D' := (fun q : SpaceModel×ℝ=>G.F (q.2,q.1)) ⁻¹' E
                let C' : Set (SpaceModel×ℝ) := {q | (q.2,q.1)∈G.F.source∧
                  q.2∈Ioo (a-r) (a+r)∧G.F (q.2,q.1)∈U}
                ∃ (W₁ W : Set SpaceModel),IsOpen W₁∧IsOpen W∧y∈W∧W⊆W₁∧W₁⊆G.V ∧
                ∃ (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
                  (base : ∀ z∈W₁,G.F (a,z)∈U)
                  (R : ActualS1ExactVisibleNativeRectangle D' C' y a),
                  e.target=W₁∧IsOpenEmbedding (fun z : W₁=>e.symm z.val)∧
                  (∀ z (Z : z∈W₁),e.symm z=p ⟨G.F (a,z),base z Z⟩)∧
                  (∀ z∈W,(e.symm z∈Vopen↔R.lo z<R.hi z)∧(e.symm z∈closure Vopen↔R.lo z≤R.hi z))∧
                  (∀ z∈Metric.ball y R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),Φ (G.F (a,z),t-a)=G.F (t,z)) ∧
                  (∀ z∈Metric.ball y R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),∀ s∈Ioo (a-R.ρ) (a+R.ρ),t<s →
                    Chronological H.g H.timeDirection (P (G.F (t,z))) (P (G.F (s,z))))∧
                  (∃ W : ActualS1LargerProductForShortTransverseChart U φ r A τ,W.e=e∧W.F=G.F∧W.a=a)∧
                  let Y : Set SpaceModel := {z | z∈Metric.ball y R.r∧R.lo z≤R.hi z}
                  ∃ (v : Y) (h : Y→ℝ),v.val=y∧h v=a∧Continuous h∧∀ z : Y,
                    h z∈Icc (R.lo z.val) (R.hi z.val) ∧
                    ∀ t∈Ioo (R.lo z.val) (R.hi z.val),G.F (t,z.val)∈E∧
                      ∃ v : H.outside,v.val=P (G.F (t,z.val)) ∧
                        (v∈H.cutComponent x₀.val↔h z=t)∧(t<h z→v∈sides.past)∧(h z<t→v∈sides.future) := by
  intro L S₀
  obtain ⟨R₀,RH,H0⟩ :=
    H.actualS1_c30r_original_marked_end_decomposition_constructs_the_real_first_clock_open_labelled_exterior_and_true_long_and_short_verticals
      x₀ original
  refine ⟨R₀,RH,?_⟩
  intro R RR C
  obtain ⟨CC,CS,Λ,K,f,Q,D₀,π,V,FE,CK,FO,Qo,CQ,πS,Do,DE,DP,back,VS,fut,width,
    τ,J,A,p,W,cov,rooms,τS,margin,B,b,Φ,Bo,DB,b₀,LC,zero,restart,native,flow,short⟩ := H0 R RR
  subst D₀
  let D₀ : Set M := Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
  let P : Q→M := π∘Subtype.val
  let D : Set Q := Subtype.val ⁻¹' (f '' (Subtype.val ⁻¹' C))
  let E : Set Q := Subtype.val ⁻¹' D₀
  have πC : ContinuousOn π Q := πS.continuousOn
  have PC : Continuous P := continuousOn_iff_continuous_domRestrict.mp πC
  obtain ⟨F,δ,δ₀,Fcover⟩ :=
    H.actualS1_structured_physical_first_atlas_constructs_the_smooth_inverse_native_catalogue_and_one_clock
      K C CC CK f FE Q Qo CQ π πC back τ V J A p W cov rooms τS VS fut margin
  obtain ⟨U,r,DU,AS,Uo,op,t2,old,UB,r₀,rd,rB,_,_,clk⟩ := short δ δ₀
  refine ⟨CC,CS,Λ,K,f,Q,D₀,π,V,FE,CK,FO,Qo,CQ,πS,Do,rfl,DP,back,VS,width,
    τ,B,b,Φ,Bo,DB,b₀,LC,zero,restart,native,flow,U,r,DU,AS,Uo,op,t2,old,UB,rB,clk,?_⟩
  intro x
  obtain ⟨k,kc,fq⟩ : ∃ k : K,k.val∈C∧f k=x.val.val := x.property
  obtain ⟨i,y,Y,xy,gap,RB⟩ := Fcover x
  let C' := F i
  let G : ActualS1LargeExactClockRectangle (Y:=SpaceModel) E τ := C'.box
  let N := C'.N
  let E₁ := C'.F
  have lS := C'.loSmooth
  have hS := C'.hiSmooth
  have simple := C'.simple
  have L : Icc (τ x.val-r) (τ x.val+r)⊆Ioo (G.a-2*G.d) (G.a+2*G.d) :=
    fun _ T=>RB ⟨by linarith only [T.1,rd],by linarith only [T.2,rd]⟩
  have reads' (z : ℝ×SpaceModel) (Z : z∈G.F.source) :
      z∈E₁.source∧ContDiffAt ℝ ∞ E₁ z∧
        E₁ z=(extChartAt STModel N.p) (P (G.F z))∧N.readsArc (fun s=>G.F (s,z.2)) z.1∧
        P (G.F z)∈(extChartAt STModel N.p).source ∧
        ∃ v,HasDerivAt (fun t=>E₁ (t,z.2)) v z.1 ∧
          ChartTimelike (coordTensor H.g N.p) (writtenTime H.timeDirection N.p) (E₁ z) v := by
    exact C'.reads z Z
  have order (q : Q) (Qh : q∈B) (t : ℝ) (TT : t∈Icc (-b) b) (T₀ : 0<t) :
      Chronological H.g H.timeDirection (P q) (P (Φ (q,t))) := (flow q Qh t TT).2.2 T₀
  have Qk : f k∈Q := fq.symm ▸ x.val.property
  have cx : x.val∈closure E := by
    have cc := H.actualS1_every_original_retained_copy_label_is_in_the_closure_of_its_own_open_copied_exterior
      K f FE.continuous Q Qo k (CK kc) Qk
    rw [fq] at cc
    apply mem_closure_iff_nhds.mpr
    intro V V₀
    rw [nhds_subtype_eq_comap] at V₀
    obtain ⟨O,O₀,VO⟩ := mem_comap.mp V₀
    obtain ⟨z,Z,ZE⟩ := mem_closure_iff_nhds.mp cc O O₀
    exact ⟨⟨z,ZE.1⟩,VO Z,ZE⟩
  refine ⟨k,kc,fq,G,N,E₁,y,Y,xy,gap,L,lS,hS,simple,reads',C'.inverseSmooth,?_⟩
  have same : P (G.F (τ x.val,y))=k.val.point := by
    rw [xy]
    change π x.val.val=k.val.point
    rw [←fq]
    exact back k Qk
  have dX : MapsTo P E H.outside := fun _ Z=>DP Z
  have rB' : 2*r≤b := by linarith only [r₀,rB]
  obtain ⟨W₁,W,W₁o,Wo,yW,WW,WV,e,base,R,eT,eOpen,erep,vis,mov,order',height⟩ :=
    H.actualS1_same_long_flow_and_short_chart_construct_its_own_true_weak_height_centered_on_the_retained_old_label
      x₀ sides k.val (CS kc) P PC τ V B b b₀ Φ LC zero native order U E Uo UB r rB' AS clk
      dX i.val C'.toActualS1TrueFirstCatalogueEntry (τ x.val) y Y
      (by rw [xy]; exact ⟨DU x.property,cx⟩) same L op
  have eV : e.target⊆G.V := by rw [eT]; exact WV
  have rb₀ : r≤b := by linarith only [AS.positive,rB]
  have full :=
    H.actualS1_large_true_native_box_and_original_long_motion_pay_the_same_entire_short_clock_for_transverse_overlap
      P PC τ V B b Φ LC zero native U UB r rb₀ AS E G N
      (fun z Z=>(reads' z Z).2.2.2.1) (τ x.val) L e eV
      (fun z Z=>base z (eT ▸ Z)) (fun z Z=>erep z (eT ▸ Z))
  exact ⟨W₁,W,W₁o,Wo,yW,WW,WV,e,base,R,eT,eOpen,erep,vis,mov,order',full,height⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_raw_c30r_retained_compact_labels_pay_every_centered_true_weak_height_on_their_one_native_short_base_with_the_same_smooth_width_observer_and_their_true_smooth_transverse_change_data
