import TOD4_TOD5_S1_ACTUAL_TRUE_INWARD_PHYSICAL_MOTION_LIFTS_JOINTLY_WITHOUT_SWITCHING_ITS_ORIGINAL_BRANCH_R2
import TOD4_TOD5_S1_ACTUAL_SAME_SIGNED_NATIVE_FLOW_FURNISHES_ALL_COMPACT_INWARD_CHARTS_WITH_ITS_TRUE_INVERSE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2400000 in
/-- A compact set of native launches on one true original branch
has one short smooth physical flow and a joint lift back into the
actual labelled space. Its original labels are recovered at zero,
and every strictly positive launch time lies in the actual interior.
The very same signed native flow has a smooth local inverse on a common time slab. -/
theorem ClassificationInput.actualS1_actual_signed_compact_native_flow_has_its_own_joint_label_lift_and_native_inverse
    (H : ClassificationInput (M:=M) (S:=S)) {I : Type*} [Finite I]
    (U V W : Set M) (Vo : IsOpen V) (VE : V⊆H.outside)
    (BR : ∀ y∈U,∃ P : OriginalLocalExteriorBranchPair H.outside y,P.pos=V∧P.neg=W)
    (F : SpaceTimeModel→SpaceTimeModel) (FS : ContDiff ℝ ∞ F)
    (p : M) (O : Set SpaceTimeModel) (Oo : IsOpen O) (pO : extChartAt STModel p p∈O)
    (d : I→SpaceTimeModel→ℝ) (DS : ∀ i,ContDiffOn ℝ 1 (d i) O)
    (OE : O⊆(extChartAt STModel p).target)
    (OU : MapsTo (extChartAt STModel p).symm O U)
    (read : ∀ z∈O,(∀ i,0<d i z)→(extChartAt STModel p).symm z∈V) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let e := extChartAt STModel p
    ∃ N : Set SpaceTimeModel,IsOpen N∧e p∈N ∧
      ∀ (K : Set L),IsCompact K→
      (∀ l∈K,l∈OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V∧
        l.point∈e.source∧e l.point∈N) →
      (∀ i l,l∈K→0≤d i (e l.point)) →
      (∀ i l,l∈K→d i (e l.point)=0→0<fderiv ℝ (d i) (e l.point) (F (e l.point))) →
      ∃ (ε : ℝ) (e0 : 0<ε) (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (T : Set (SpaceTimeModel×ℝ)),
        IsOpen T∧ContDiffOn ℝ ∞ Φ T ∧
        (∀ l : K,∀ t∈Icc (0:ℝ) ε,
          (e l.val.point,t)∈T∧Φ (e l.val.point,t)∈O∧
          HasDerivAt (fun s=>Φ (e l.val.point,s)) (F (Φ (e l.val.point,t))) t) ∧
        (∀ t∈Icc (-ε) ε,∃ E : OpenPartialHomeomorph SpaceTimeModel SpaceTimeModel,
          (fun l : L=>e l.point) '' K⊆E.source ∧ (∀ x,E x=Φ (x,t)) ∧ (∀ y,E.symm y=Φ (y,-t)) ∧
          ContDiffOn ℝ ∞ E E.source∧ContDiffOn ℝ ∞ E.symm E.target) ∧
        ∃ b : K×Icc (0:ℝ) ε→L,Continuous b ∧
          (∀ l : K,b (l,⟨0,le_rfl,e0.le⟩)=l.val) ∧
          (∀ s,(b s).point=e.symm (Φ (e s.1.val.point,s.2.val))) ∧
          (∀ s,b s∈OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V) ∧
          ∀ s,0<s.2.val→(b s).point∈H.outside := by
  intro L e
  obtain ⟨N,No,pN,NO,build⟩ := actualS1_one_signed_native_flow_enters_all_true_faces_and_keeps_its_own_smooth_inverse
    (I:=I) F FS (e p) O Oo pO
  refine ⟨N,No,pN,?_⟩
  intro K Kc kr d0 inward
  let z : K→SpaceTimeModel := fun l=>e l.val.point
  let K' := (fun l : L=>e l.point) '' K
  have zs : ContinuousOn (fun l : L=>e l.point) K :=
    (continuousOn_extChartAt p).comp OriginalExteriorSideGerm.point_continuous.continuousOn
      (fun l L=>(kr l L).2.1)
  have K'c : IsCompact K' := Kc.image_of_continuousOn zs
  have K'N : K'⊆N := by
    rintro _ ⟨l,L,rfl⟩
    exact (kr l L).2.2
  have d0' (i : I) (x : SpaceTimeModel) (X : x∈K') : 0≤d i x := by
    obtain ⟨l,L,rfl⟩ := X
    exact d0 i l L
  have d1' (i : I) (x : SpaceTimeModel) (X : x∈K') (Z : d i x=0) :
      0<fderiv ℝ (d i) x (F x) := by
    obtain ⟨l,L,rfl⟩ := X
    exact inward i l L Z
  obtain ⟨Φ,T,ε,ε0,To,TS,zero,jet,entry,inv⟩  := build K' K'c K'N d DS d0' d1'
  let τ : Icc (0:ℝ) ε := ⟨0,le_rfl,ε0.le⟩
  have Kz (l : K) : z l∈K' := ⟨l.val,l.property,rfl⟩
  have time (l : K) (t : ℝ) (T' : t∈Icc (0:ℝ) ε) : (z l,t)∈T := by
    rcases lt_or_eq_of_le T'.1 with P|P
    · exact (entry _ (Kz l) t ⟨P,T'.2⟩).1
    · rw [←P]
      exact (zero _ (Kz l)).1
  have O' (l : K) (t : ℝ) (T' : t∈Icc (0:ℝ) ε) : Φ (z l,t)∈O := by
    rcases lt_or_eq_of_le T'.1 with P|P
    · exact (entry _ (Kz l) t ⟨P,T'.2⟩).2.1
    · rw [←P,(zero _ (Kz l)).2]
      exact NO (K'N (Kz l))
  let Z := K×ℝ
  let A : Set Z := Prod.snd ⁻¹' Icc (0:ℝ) ε
  let f (s : Z) := e.symm (Φ (z s.1,s.2))
  have zc : Continuous z := continuousOn_iff_continuous_domRestrict.mp zs
  have fc : ContinuousOn f A := by
    let a : Z→SpaceTimeModel×ℝ := fun x=>(z x.1,x.2)
    have ac : Continuous a := (zc.comp continuous_fst).prodMk continuous_snd
    have aT : MapsTo a A T := fun x X=>time x.1 x.2 X
    have T' : MapsTo (Φ∘a) A e.target := fun x X=>OE (O' x.1 x.2 X)
    exact (continuousOn_extChartAt_symm p).comp (TS.continuousOn.comp ac.continuousOn aT) T'
  have mf : MapsTo f A (closure V∩U) := by
    intro s X
    have T : s.2∈Icc (0:ℝ) ε := X
    refine ⟨?_,OU (O' s.1 s.2 T)⟩
    rcases lt_or_eq_of_le T.1 with P|P
    · exact subset_closure (read _ (O' s.1 s.2 T) (entry _ (Kz s.1) s.2 ⟨P,T.2⟩).2.2)
    · change e.symm (Φ (z s.1,s.2))∈closure V
      rw [←P,(zero _ (Kz s.1)).2]
      change e.symm (e s.1.val.point)∈closure V
      rw [e.left_inv (kr s.1.val s.1.property).2.1,mem_closure_iff_nhdsWithin_neBot]
      rw [←original_actual_persistent_one_side_window_preserves_its_exact_filter H.outside U V W BR
        s.1.val (kr s.1.val s.1.property).1]
      exact s.1.val.germ_neBot
  obtain ⟨c,cc,proj,inside,read0⟩ :=
    original_actual_inward_motion_has_joint_lift_on_its_chosen_persistent_branch
      H.outside U V W Vo VE BR A f fc mf
  let i (s : K×Icc (0:ℝ) ε) : A := ⟨(s.1,s.2.val),s.2.property⟩
  let b := c∘i
  have ic : Continuous i := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  refine ⟨ε,ε0,Φ,T,To,TS,fun l t tT=>⟨time l t tT,O' l t tT,jet _ (time l t tT)⟩,
    inv,b,cc.comp ic,?_,fun s=>(proj (i s)).1,?_,?_⟩
  · intro l
    have E : l.val.point=f (i (l,τ)).val := by
      change l.val.point=e.symm (Φ (z l,0))
      rw [(zero _ (Kz l)).2]
      exact (e.left_inv (kr l.val l.property).2.1).symm
    exact read0 (i (l,τ)) l.val (kr l.val l.property).1 E
  · intro s
    change (b s).point∈U ∧ V∈(b s).germ
    have first := (proj (i s)).1
    have last := (proj (i s)).2
    change (b s).point=f (i s).val at first
    change (b s).germ=𝓝[V] (f (i s).val) at last
    rw [first,last]
    exact ⟨(mf (i s).property).2,self_mem_nhdsWithin⟩
  · intro s s0
    have Y : f (i s).val∈V := read _ (O' s.1 s.2.val s.2.property)
      (entry _ (Kz s.1) s.2.val ⟨s0,s.2.property.2⟩).2.2
    exact (inside (i s) Y).1

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_signed_compact_native_flow_has_its_own_joint_label_lift_and_native_inverse
