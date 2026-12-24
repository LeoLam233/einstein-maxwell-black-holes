import TOD2_CORNER_ACTUAL_COMPACT_PATCH_OVERLAPS_DETERMINE_UNIFORM_NORMAL_RADIUS_M13
import TOD4_TOD5_S1_ACTUAL_FINITE_TRUE_INWARD_FLOW_BOXES_PASTE_ONE_JOINT_LABELLED_MOTION_R4

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 1800000 in
/-- The real signed clock is selected after shrinking a finite
cover of the original compact carrier. On each closed overlap
both local trajectories stay in both original rooms at that same
clock. Exact uniqueness within the overlap thus pastes one
continuous signed motion, on an actual open neighborhood of the
entire carrier, without identifying distinct physical labels. -/
theorem actualS1_compact_original_vertical_rooms_paste_one_signed_motion_after_shrinking
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (K : Set X) (Kc : IsCompact K)
    (U : ι→Set X) (Uo : ∀ i,IsOpen (U i)) (KU : K⊆⋃ i,U i)
    (r : ι→ℝ) (r0 : ∀ i,0<r i) (φ : ι→X×ℝ→X)
    (φC : ∀ i,ContinuousOn (φ i) (U i×ˢIoo (-(r i)) (r i)))
    (zero : ∀ i,∀ x∈U i,φ i (x,0)=x)
    (unique : ∀ i j,∀ x∈U i∩U j,∀ d>0, d≤r i→d≤r j→
      (∀ t∈Ioo (-d) d,φ i (x,t)∈U i∩U j∧φ j (x,t)∈U i∩U j)→
      ∀ t∈Ioo (-d) d,φ i (x,t)=φ j (x,t)) :
    ∃ (W : Set X) (d : ℝ) (Φ : X×ℝ→X)
      (idx : K→ι) (V : K→Set X) (J : Finset K),
      IsOpen W ∧ K⊆W ∧ 0<d ∧ ContinuousOn Φ (W×ˢIcc (-d) d) ∧
      (∀ x∈W,Φ (x,0)=x) ∧ W=⋃ i∈J,V i ∧
      (∀ i∈J,closure (V i)⊆U (idx i)∧d<r (idx i)) ∧
      ∀ i∈J,∀ x∈V i,∀ t∈Icc (-d) d,Φ (x,t)=φ (idx i) (x,t) := by
  classical
  obtain ⟨idx,V,J,S,C⟩ := WedgeEdge.gnc_actual_finite_relatively_compact_label_chart_shrinking K Kc U Uo KU
  let W := ⋃ i∈J,V i
  have Wo : IsOpen W := isOpen_iUnion fun i=>isOpen_iUnion fun _=>(S i).1
  have UV (i : K) : V i⊆U (idx i) := subset_closure.trans (S i).2.2.1
  let room (i j : K) := U (idx i)∩U (idx j)
  have roomO (i j : K) : IsOpen (room i j) := (Uo _).inter (Uo _)
  let slab (i j : K) := (U (idx i)×ˢIoo (-(r (idx i))) (r (idx i)))∩
    φ (idx i) ⁻¹' room i j
  have slabO (i j : K) : IsOpen (slab i j) :=
    (φC _).isOpen_inter_preimage ((Uo _).prod isOpen_Ioo) (roomO i j)
  let L (i j : K) :=
    (fun p : X×(ℝ×ℝ)=>(p.1,p.2.1)) ⁻¹' slab i j ∩
    (fun p : X×(ℝ×ℝ)=>(p.1,p.2.2)) ⁻¹' slab j i
  have LO (i j : K) : IsOpen (L i j) :=
    ((slabO i j).preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
      ((slabO j i).preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have Z (i j : K) (x : X) (X : x∈closure (V i)∩closure (V j)) :
      (x,((0:ℝ),0))∈L i j := by
    have A := (S i).2.2.1 X.1
    have B := (S j).2.2.1 X.2
    change (x,0)∈slab i j∧(x,0)∈slab j i
    exact ⟨⟨⟨A,neg_lt_zero.mpr (r0 _),r0 _⟩,by
      change φ (idx i) (x,0)∈room i j
      rw [zero (idx i) x A]
      exact ⟨A,B⟩⟩,⟨⟨B,neg_lt_zero.mpr (r0 _),r0 _⟩,by
      change φ (idx j) (x,0)∈room j i
      rw [zero (idx j) x B]
      exact ⟨B,A⟩⟩⟩
  obtain ⟨ε,ε0,E⟩ := WedgeEdge.gnc_actual_finite_closed_chart_overlaps_have_one_strict_normal_width
    J V (fun i _=>(S i).2.2.2) L (fun i _ j _=>LO i j) (fun i _ j _ x X=>Z i j x X)
  have lower (P : Finset K) : ∃ h>0, h≤ε∧∀ i∈P,h≤r (idx i) := by
    induction P using Finset.induction_on with
    | empty => exact ⟨ε,ε0,le_rfl,by simp⟩
    | @insert i P N IH =>
      obtain ⟨h,h0,hε,H⟩ := IH
      refine ⟨min h (r (idx i)),lt_min h0 (r0 _),(min_le_left _ _).trans hε,?_⟩
      intro j J'
      rcases Finset.mem_insert.mp J' with rfl|J'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (H j J')
  obtain ⟨h,h0,hε,hr⟩ := lower J
  let d := h/2
  have d0 : 0<d := half_pos h0
  have dh : d<h := half_lt_self h0
  have dr (i : K) (I : i∈J) : d<r (idx i) := dh.trans_le (hr i I)
  have overlap (i j : K) (I : i∈J) (J' : j∈J) (x : X) (X : x∈V i∩V j)
      (t : ℝ) (T : t∈Ioo (-h) h) : φ (idx i) (x,t)=φ (idx j) (x,t) := by
    refine unique (idx i) (idx j) x ⟨UV i X.1,UV j X.2⟩ h h0 (hr i I) (hr j J') ?_ t T
    intro a A
    have Z' := E i I j J' x ⟨subset_closure X.1,subset_closure X.2⟩ a a
      ((abs_lt.mpr A).trans_le hε) ((abs_lt.mpr A).trans_le hε)
    change (x,a)∈slab i j∧(x,a)∈slab j i at Z'
    exact ⟨Z'.1.2,⟨Z'.2.2.2,Z'.2.2.1⟩⟩
  have cv (x : W) : ∃ i∈J,x.val∈V i := by
    simpa only [W,mem_iUnion,exists_prop] using x.property
  choose i iJ iV using cv
  let Φ (p : X×ℝ) := if A : p.1∈W then φ (idx (i ⟨p.1,A⟩)) p else p.1
  have read (p : X×ℝ) (j : K) (J' : j∈J) (X : p.1∈V j) (T : p.2∈Ioo (-h) h) :
      Φ p=φ (idx j) p := by
    have A : p.1∈W := mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨J',X⟩⟩
    rw [show Φ p=φ (idx (i ⟨p.1,A⟩)) p by simp [Φ,A]]
    exact overlap _ j (iJ ⟨p.1,A⟩) J' p.1 ⟨iV ⟨p.1,A⟩,X⟩ p.2 T
  have inc : Icc (-d) d⊆Ioo (-h) h := fun t T=>⟨(neg_lt_neg dh).trans_le T.1,T.2.trans_lt dh⟩
  have ΦC : ContinuousOn Φ (W×ˢIcc (-d) d) := by
    intro p P
    let j := i ⟨p.1,P.1⟩
    have J' : j∈J := iJ _
    have X₀ : p.1∈V j := iV _
    have P' : p∈U (idx j)×ˢIoo (-(r (idx j))) (r (idx j)) :=
      ⟨UV j X₀,(neg_lt_neg (dr j J')).trans_le P.2.1,P.2.2.trans_lt (dr j J')⟩
    have A := (φC (idx j) p P').continuousAt (((Uo _).prod isOpen_Ioo).mem_nhds P')
    have V' : IsOpen (Prod.fst ⁻¹' V j : Set (X×ℝ)) := (S j).1.preimage continuous_fst
    have T' : IsOpen (Prod.snd ⁻¹' Ioo (-h) h : Set (X×ℝ)) := isOpen_Ioo.preimage continuous_snd
    have ev : Φ=ᶠ[𝓝 p] φ (idx j) := by
      filter_upwards [V'.eventually_mem X₀,T'.eventually_mem (inc P.2)] with q X' Q
      exact read q j J' X' Q
    exact (A.congr_of_eventuallyEq ev).continuousWithinAt
  refine ⟨W,d,Φ,idx,V,J,Wo,C,d0,ΦC,?_,rfl,fun i I=>⟨(S i).2.2.1,dr i I⟩,?_⟩
  · intro x X
    let j := i ⟨x,X⟩
    rw [read (x,0) j (iJ _) (iV _) ⟨neg_lt_zero.mpr h0,h0⟩]
    exact zero _ x (UV _ (iV ⟨x,X⟩))
  · exact fun j J' x X t T=>read (x,t) j J' X (inc T)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_compact_original_vertical_rooms_paste_one_signed_motion_after_shrinking

