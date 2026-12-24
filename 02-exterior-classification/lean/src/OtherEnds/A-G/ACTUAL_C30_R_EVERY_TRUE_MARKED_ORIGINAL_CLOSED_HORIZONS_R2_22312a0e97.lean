import TOD6_OTHER_END_ACTUAL_C30R_EVERY_REAL_DOUBLE_AND_ORDINARY_FINITE_LABEL_OF_ONE_TRUE_SPACELIKE_SECTION_OWNS_THE_FULL_LOCAL_CLOSED_TRACE_OF_ITS_OWN_SELECTED_EXTERIOR_AND_THE_UNCLIPPED_TWO_ROOT_ANGULAR_GRAPH
import C30RNativeFiniteEdgeSingleMarkedRecutR2
import TOD4_TOD5_S1_ACTUAL_THE_DISTINGUISHED_NATIVE_SMOOTHED_SECTION_HAS_ITS_OWN_ENTIRE_FINITE_SEPARATED_EDGE_WITH_NO_REPLACEMENT_OF_THE_CUT_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
variable [MeasurableSpace M] [BorelSpace M]

/-- The missing set-germ in the §5 mixed-origin atlas is a theorem about
the actual terminal section, not a hypothesis about an independently chosen
edge.  At double points only the correct separated side is used. -/
theorem ClassificationInput.other_end_actual_the_original_finite_section_edge_germ_equals_the_own_smooth_physical_trace_on_the_two_closed_horizons_at_each_real_marked_label
    (H : ClassificationInput (M:=M) (S:=S)) (core : Set H.outside)
    (Gc : IsClosed core) (Pc : IsPreconnected core) (Nc : core.Nonempty)
    (l : ActualS1OriginalLabel H) (hit : l∈closure (actualS1OriginalInteriorLabels H core))
    (nDOC : l.point∉H.outside)
    (t₀ : ℝ) (y₀ : SpaceModel) (A : ActualS1NativeTerminalFinitePhysicalFace H l.point t₀ y₀)
    (V₀ U₀ : Set M) (Vg : l.germ=𝓝[V₀] l.point) (Uo : IsOpen U₀) (Up : l.point∈U₀)
    (old : ∀u:H.outside,u.val∈U₀∩V₀→(u∈core↔A.rho u.val=0)) :
    let Ed := closure (actualS1OriginalInteriorLabels H core)∩{w | w.point∉H.outside}
    let K : Set M := {w | ∃v:SpaceModel,(A.height v,v)∈A.F.source ∧ A.F (A.height v,v)=(extChartAt STModel A.m) w}
    ∀ᶠ w in 𝓝 l,w∈Ed↔w.point∈K∩(H.HplusClosed∪H.HminusClosed) := by
  classical
  intro Ed K
  obtain ⟨t,tG⟩:=Nc
  have self : connectedComponentIn core t=core :=
    subset_antisymm (connectedComponentIn_subset core t) (Pc.subset_connectedComponentIn tG Subset.rfl)
  obtain ⟨N,V,W,No,Vo,_,VE,pers,lWin,_⟩ :=
    H.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch
      l univ U₀ isOpen_univ (mem_univ _) Uo Up
  have vg : l.germ=𝓝[V] l.point :=
    (original_actual_persistent_one_branch_detects_same_side_window H.outside N V
      (fun u U=>by obtain ⟨B,b,_⟩:=pers u U; exact ⟨B,Or.inl b.symm⟩) l lWin).2
  have sV : ∀ᶠ q in 𝓝 l.point,(q∈V)=(q∈V₀) :=
    nhdsWithin_eq_iff_eventuallyEqSet.mp (vg.symm.trans Vg)
  let Good : Set M := N∩{q | q∈V→∀o:q∈H.outside,((⟨q,o⟩:H.outside)∈core↔q∈K)}
  have good : Good∈𝓝 l.point := by
    filter_upwards [No.mem_nhds lWin.1,Uo.mem_nhds Up,sV,A.zero_germ] with q qN qU sides zero
    exact ⟨qN,fun qV o=>(old ⟨q,o⟩ ⟨qU,Eq.mp sides qV⟩).trans zero⟩
  let P₀ := chronoPast H.g H.timeDirection H.saturatedEnd
  let F₀ := chronoFuture H.g H.timeDirection H.saturatedEnd
  have cp : H.outside⊆P₀ := fun _ Q=>Q.1
  have cf : H.outside⊆F₀ := fun _ Q=>Q.2
  have notD {p : M} (cl : p∈closure H.outside) (nd : p∉H.outside) :
      p∈H.HplusClosed∪H.HminusClosed := by
    by_cases q : p∈P₀
    · exact Or.inr ⟨closure_mono cf cl,fun h=>nd ⟨q,interior_subset h⟩⟩
    · exact Or.inl ⟨closure_mono cp cl,fun h=>q (interior_subset h)⟩
  have finish (side : Set M) (SD : side⊆H.outside) (B : ActualS1FiniteHalfRoom l.point K side)
      (sub : B.U⊆Good) (same : ∀q∈B.U,q∈V↔q∈side)
      (dense : ∀q∈B.U,q∈closure (K∩side)↔q∈K∩closure side) :
      ∀ᶠ w in 𝓝 l,w∈Ed↔w.point∈K∩(H.HplusClosed∪H.HminusClosed) := by
    let Win := OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) B.U V
    have ps : ∀q∈B.U,∃D:OriginalLocalExteriorBranchPair H.outside q,D.pos=V∧D.neg=W :=
      fun q Q=>pers q (sub Q).1
    have read (u:H.outside) (uV:u.val∈B.U∩V) : u∈core↔u.val∈K := (sub uV.1).2 uV.2 u.property
    have h₀ : l∈closure (actualS1OriginalInteriorLabels H (connectedComponentIn core t)) := self.symm ▸ hit
    obtain ⟨winO,lW,_,_,points⟩ :=
      H.actualS1_the_same_local_half_room_is_the_distinguished_component_and_gives_one_connected_open_room_of_its_separated_finite_edge
        core Gc t tG l K side V W B Vo VE ps lWin.2 same read h₀
    rw [self] at points
    obtain ⟨e,back⟩ := original_actual_persistent_branch_label_lifts_closed_window_reads_point
      H.outside B.U V W ps
    filter_upwards [winO.mem_nhds lW] with w hW
    let a : ↥Win := ⟨w,hW⟩
    have wU : w.point∈B.U := hW.1
    have wc : w.point∈closure V := (back a) ▸ (e.symm a).property.1
    have cs : w.point∈closure side := by
      refine mem_closure_iff_nhds.mpr ?_
      intro J Jn
      obtain ⟨x,hx,xV⟩ := mem_closure_iff_nhds.mp wc (J∩B.U) (inter_mem Jn (B.open_U.mem_nhds wU))
      exact ⟨x,hx.1,(same x hx.2).mp xV⟩
    have wV (inside : w.point∈H.outside) : w.point∈V := by
      have Vnear : V∈w.germ := hW.2
      rw [original_exterior_interior_all_label_filters_are_actual_nhds H.outside w inside] at Vnear
      exact mem_of_mem_nhds Vnear
    have horizon : w.point∈H.HplusClosed∪H.HminusClosed ↔ w.point∉H.outside := by
      refine ⟨?_,notD (closure_mono VE wc)⟩
      intro wF o
      have vi : w.point∈interior V := Vo.interior_eq.symm ▸ wV o
      rcases wF with f|f
      · exact f.2 (interior_mono (VE.trans cp) vi)
      · exact f.2 (interior_mono (VE.trans cf) vi)
    have localEq : w∈Ed ↔ w.point∈(B.U∩closure (K∩side))\side := by
      constructor
      · intro wE
        rw [←points]
        exact ⟨w,⟨hW,wE⟩,rfl⟩
      · intro wphys
        rw [←points] at wphys
        obtain ⟨u,uEd,uP⟩:=wphys
        let b:↥Win:=⟨u,uEd.1⟩
        have z:e.symm b=e.symm a:=Subtype.ext ((back b).trans (uP.trans (back a).symm))
        have zz:u=w:=congrArg Subtype.val (e.symm.injective z)
        exact zz ▸ uEd.2
    constructor
    · intro h
      have wP:=localEq.mp h
      exact ⟨((dense _ wU).mp wP.1.2).1,horizon.mpr (fun o=>wP.2 ((same _ wU).mp (wV o)))⟩
    · intro h
      exact localEq.mpr ⟨⟨wU,(dense _ wU).mpr ⟨h.1,cs⟩⟩,fun hs=>(horizon.mp h.2) (SD hs)⟩
  have ordinary (ord : (l.point∈H.HplusClosed∧l.point∉H.HminusClosed)∨
      (l.point∈H.HminusClosed∧l.point∉H.HplusClosed)) :
      ∀ᶠ w in 𝓝 l,w∈Ed↔w.point∈K∩(H.HplusClosed∪H.HminusClosed) := by
    have eg:=H.other_end_actual_ordinary_label_is_single_exterior_germ l ord
    have eqs : ∀ᶠ q in 𝓝 l.point,(q∈V)=(q∈H.outside) := nhdsWithin_eq_iff_eventuallyEqSet.mp (vg.symm.trans eg)
    let G := Good∩{q | q∈V↔q∈H.outside}
    have gn : G∈𝓝 l.point := inter_mem good (eqs.mono (fun _ q=>Iff.of_eq q))
    obtain ⟨_,B,bu,_,dense⟩ :=
      H.other_end_actual_both_ordinary_labels_have_the_full_original_finite_section_trace_in_their_own_interior_closure
        l ord K A.rho A.rho_smooth A.rho_zero A.zero_germ A.tangent_positive G gn
    exact finish H.outside Subset.rfl B (bu.trans inter_subset_left) (fun _ u=>(bu u).2) dense
  by_cases b : l.point∈H.HplusClosed∩H.HminusClosed
  · obtain ⟨side,_,SD,_,B,sub,same,_,dense⟩ :=
      H.other_end_actual_every_original_double_finite_label_keeps_all_of_its_true_section_trace_in_the_closure_of_the_chosen_side
        l b.1 b.2 K A.rho A.rho_smooth A.rho_zero A.zero_germ A.tangent_positive V vg Good good
    exact finish side SD B sub same dense
  · rcases notD (original_actual_side_germ_base_point_in_exterior_closure H.outside l) nDOC with f|f
    · exact ordinary (Or.inl ⟨f,fun h=>b ⟨f,h⟩⟩)
    · exact ordinary (Or.inr ⟨f,fun h=>b ⟨h,f⟩⟩)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_original_finite_section_edge_germ_equals_the_own_smooth_physical_trace_on_the_two_closed_horizons_at_each_real_marked_label
