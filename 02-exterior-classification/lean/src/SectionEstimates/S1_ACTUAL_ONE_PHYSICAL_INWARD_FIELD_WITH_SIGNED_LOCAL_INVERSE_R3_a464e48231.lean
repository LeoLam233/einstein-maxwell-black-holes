import TOD4_TOD5_S1_ACTUAL_SIGNED_COMPACT_NATIVE_INWARD_LAUNCHES_PRODUCE_ONE_JOINT_LABELLED_FLOW_AND_NATIVE_INVERSE
import TOD4_TOD5_S1_ACTUAL_EVERY_OPEN_ORIGINAL_LABEL_NEIGHBOURHOOD_CONTAINS_A_TRUE_PERSISTENT_BRANCH_WINDOW_R3
import TOD4_TOD5_S1_ACTUAL_TRUE_LOCAL_INWARD_FLOW_HAS_ITS_OWN_SMOOTH_SIGNED_INVERSE_NEAR_ZERO_R2
import TOD4_TOD5_S1_ACTUAL_EVERY_ORIGINAL_LABEL_OWNS_A_REAL_PERSISTENT_INWARD_NATIVE_ROOM_R2
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_SEPARATED_PROPER_PROJECTION_SUPPLIES_COMPACT_LABEL_BUFFERS_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 3000000 in
/-- The one genuinely inward smooth field, rather than an independently
chosen ODE family, produces a local joint motion of a whole compact
label neighborhood. Every launch uses its own original source label
and every short strictly positive time is in the open original DOC.
The same selected flow also has the original native signed inverse. -/
theorem ClassificationInput.actualS1_actual_strict_inward_germ_produces_true_compact_labelled_flow_with_its_signed_local_inverse
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (O : Set L) (_Oo : IsOpen O) (v : (x : L)→TVec x.point)
      (l : L) (_lO : l∈O) (R : ActualS1OriginalInwardLabelRoom H l),
      let e := extChartAt STModel l.point
      let z := e l.point
      (∃ (A : SpaceTimeModel→SpaceTimeModel) (W : Set SpaceTimeModel),IsOpen W∧z∈W ∧
        ContDiffOn ℝ ∞ A W ∧ (fun y : L=>chartForward l.point y.point (v y))=ᶠ[𝓝 l]
          (fun y : L=>A (e y.point))) →
      (∀ y∈O∩R.U,∀ j,R.d j (e y.point)=0→
        0<fderiv ℝ (R.d j) (e y.point) (chartForward l.point y.point (v y))) →
      ∃ (K : Set L) (ε : ℝ) (ε0 : 0<ε) (Φ : SpaceTimeModel×ℝ→SpaceTimeModel)
        (T : Set (SpaceTimeModel×ℝ)) (b : K×Icc (0:ℝ) ε→L),
        IsCompact K ∧ l∈interior K ∧ K⊆O ∧ IsOpen T ∧ ContDiffOn ℝ ∞ Φ T ∧
        Continuous b ∧ (∀ x : K,b (x,⟨0,le_rfl,ε0.le⟩)=x.val) ∧
        (∀ s,b s∈O ∧ (b s).point∈e.source∧ e (b s).point=Φ (e s.1.val.point,s.2.val)) ∧
        (∀ s,0<s.2.val→(b s).point∈H.outside) ∧
        (∀ t∈Icc (-ε) ε,∃ E : OpenPartialHomeomorph SpaceTimeModel SpaceTimeModel,
          (fun l : L=>e l.point) '' K⊆E.source ∧ (∀ x,E x=Φ (x,t)) ∧ (∀ y,E.symm y=Φ (y,-t)) ∧
          ContDiffOn ℝ ∞ E E.source∧ContDiffOn ℝ ∞ E.symm E.target) ∧
        (∀ x : K,∀ t : Icc (0:ℝ) ε,(e x.val.point,t.val)∈T ∧
          HasDerivAt (fun s=>Φ (e x.val.point,s)) (chartForward l.point (b (x,t)).point (v (b (x,t)))) t.val) := by
  intro L O Oo v l lO R e z smooth inward
  obtain ⟨A,W,Wo,zW,AS,field⟩ := smooth
  obtain ⟨F,FS,FA⟩ := actualS1_same_local_inward_native_germ_has_global_smooth_cutoff_extension A z W Wo zW AS
  obtain ⟨N,NA,No,zN⟩ := _root_.mem_nhds_iff.mp FA
  obtain ⟨Y,fieldY,Yo,lY⟩ := _root_.mem_nhds_iff.mp field
  let Q : Set L := (O∩R.U)∩Y
  have Qo : IsOpen Q := (Oo.inter R.Uo).inter Yo
  have lQ : l∈Q := ⟨⟨lO,R.center⟩,lY⟩
  obtain ⟨P,V,W',Po,Vo,_,VE,BR,lP,PQ⟩ :=
    H.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch l Q e.source
      Qo lQ (isOpen_extChartAt_source l.point) (mem_extChartAt_source l.point)
  have select (y : L) (Y : y∈OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) P V) :
      y∈O∩R.U ∧ chartForward l.point y.point (v y)=A (e y.point) :=
    ⟨(PQ Y).1,fieldY (PQ Y).2⟩
  let sign : Set M := {x | ∀ j,0<R.d j (e x)}
  have G : l.germ=𝓝[sign] l.point := (R.reads l R.center).2.1
  have G' := original_actual_persistent_one_side_window_preserves_its_exact_filter H.outside P V W' BR l lP
  have E : V=ᶠ[𝓝 l.point] sign := nhdsWithin_eq_iff_eventuallyEqSet.mp (G'.symm.trans G)
  obtain ⟨B,BE,Bo,lB⟩ := _root_.mem_nhds_iff.mp E
  have dS : ∀ᶠ x in 𝓝 z,∀ j,ContDiffAt ℝ 1 (R.d j) x :=
    Filter.eventually_all.mpr (fun j=>((R.reads l R.center).2.2 j).1.eventually (by decide))
  obtain ⟨D,DD,Do,zD⟩ := _root_.mem_nhds_iff.mp dS
  let U := (e.target∩e.symm ⁻¹' (P∩B))∩(D∩N)
  have Uo : IsOpen U := ((continuousOn_extChartAt_symm l.point).isOpen_inter_preimage
    (isOpen_extChartAt_target l.point) (Po.inter Bo)).inter (Do.inter No)
  have zU : z∈U := by
    refine ⟨⟨e.map_source (mem_extChartAt_source l.point),?_⟩,zD,zN⟩
    change e.symm (e l.point)∈P∩B
    rw [e.left_inv (mem_extChartAt_source l.point)]
    exact ⟨lP.1,lB⟩
  have Ch : U⊆e.target := fun _ X=>X.1.1
  have toP : MapsTo e.symm U P := fun _ X=>X.1.2.1
  have DS (j : Bool) : ContDiffOn ℝ 1 (R.d j) U := fun x X=>(DD X.2.1 j).contDiffWithinAt
  have side (x : SpaceTimeModel) (X : x∈U) (D : ∀ j,0<R.d j x) : e.symm x∈V := by
    have L' : e.symm x∈sign := by
      change ∀ j,0<R.d j (e (e.symm x))
      rw [e.right_inv (Ch X)]
      exact D
    exact (Iff.of_eq (BE X.1.2.2)).mpr L'
  obtain ⟨S,So,zS,flow⟩ := H.actualS1_actual_signed_compact_native_flow_has_its_own_joint_label_lift_and_native_inverse
    P V W' Vo VE BR F FS l.point U Uo zU R.d DS Ch toP side
  let T' : Set L := OriginalExteriorSideGerm.sideWindow P V ∩
    (fun y : L=>y.point) ⁻¹' (e.source∩e ⁻¹' (S∩N))
  have T'o : IsOpen T' := (OriginalExteriorSideGerm.isOpen_side_window P V Po Vo).inter
    (((continuousOn_extChartAt l.point).isOpen_inter_preimage (isOpen_extChartAt_source l.point) (So.inter No)).preimage
      OriginalExteriorSideGerm.point_continuous)
  have lT' : l∈T' := ⟨lP,mem_extChartAt_source _,zS,zN⟩
  obtain ⟨K,Kc,_,lK,KT⟩ := H.actualS1_original_proper_projection_supplies_closed_buffer_in_any_true_label_window l T' T'o lT'
  have launch (x : L) (X : x∈K) : x∈T' := KT X
  have K0 : ∀ j x,x∈K→0≤R.d j (e x.point) :=
    fun j x X=>((R.reads x (select x (launch x X).1).1.2).2.2 j).2.1
  have K1 (j : Bool) (x : L) (X : x∈K) (Z : R.d j (e x.point)=0) :
      0<fderiv ℝ (R.d j) (e x.point) (F (e x.point)) := by
    rw [NA (launch x X).2.2.2,←(select x (launch x X).1).2]
    exact inward x (select x (launch x X).1).1 j Z
  obtain ⟨ε,ε0,Φ,T,To,TS,dΦ,inv,b,bc,init,project,window,positive⟩ :=
    flow K Kc (fun x X=>⟨(launch x X).1,(launch x X).2.1,(launch x X).2.2.1⟩) K0 K1
  have value (s : K×Icc (0:ℝ) ε) : e (b s).point=Φ (e s.1.val.point,s.2.val) := by
    rw [project s,e.right_inv (Ch (dΦ s.1 s.2.val s.2.property).2.1)]
  have native (s : K×Icc (0:ℝ) ε) : F (Φ (e s.1.val.point,s.2.val))=
      chartForward l.point (b s).point (v (b s)) := by
    rw [NA ((dΦ s.1 s.2.val s.2.property).2.1).2.2,←value s]
    exact (select (b s) (window s)).2.symm
  refine ⟨K,ε,ε0,Φ,T,b,Kc,lK,fun x X=>(select x (launch x X).1).1.1,To,TS,bc,init,
    fun s=>⟨(select (b s) (window s)).1.1,((R.reads _ (select (b s) (window s)).1.2)).1,value s⟩,
    positive,inv,?_⟩
  intro x t
  have D := (dΦ x t.val t.property).2.2
  rw [native (x,t)] at D
  exact ⟨(dΦ x t.val t.property).1,D⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_strict_inward_germ_produces_true_compact_labelled_flow_with_its_signed_local_inverse
