import C30RSeatSpin.OriginalPhysicalTheActuallyDistinctEndBoundaryGeneratesItsOwnModTwoSecondClassesWithoutReplacingAnyAngularComponent
import C30RSeatSpin.OriginalPhysicalCutAndItsSmoothLiftKeepTheEntireSameADMHarmonicFrame

/-!
The actual angular types are allowed to vary between the physical ends.
The native obstruction is measured in the same oriented atlas on the same
old compact cut. Any true stable boundary frame suffices, even if no
single old measuring window contains that whole boundary. The exact same
fully registered ADM Cartesian chart survives the resulting global lift.
-/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford PairedGeometry RestHarmonic SpatialChartCovariance
open scoped Topology ContDiff Matrix unitInterval
noncomputable section
set_option autoImplicit false

universe u v w
variable {X : Type u} {ι : Type v} {Y : ι→Type w}
  [TopologicalSpace X] [∀i,TopologicalSpace (Y i)]

private theorem actualDistinctEndMotion
    (C:∀i : ι,ActualTopologicalProductCollar X (Y i)) (b:ι→ℝ) (hb:∀i,(C i).lower<b i)
    (sep:Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) (J:Finset ι) :
    ∃F:unitInterval×X→X,Continuous F ∧
      (∀t x i,i∈J → x∈(C i).U → F (t,x)=(C i).actualSpinMoveOnPhysicalCollar (b i) (hb i) (t,x)) ∧
      ∀t x,(∀i∈J,x∉(C i).U) → F (t,x)=x := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨Prod.snd,continuous_snd,fun _ _ i hi=>(Finset.notMem_empty i hi).elim,fun _ _ _=>rfl⟩
  | @insert i J hi ih =>
    obtain ⟨F,fc,inner,outer⟩:=ih
    let g:=fun v:unitInterval×X=>(C i).actualSpinMoveOnPhysicalCollar (b i) (hb i) (v.1,F v)
    refine ⟨g,((C i).actual_spin_time_dependent_physical_collar_map_is_continuous _ _).comp
      (continuous_fst.prodMk fc),?_,?_⟩
    · intro t x j hj hx
      change (C i).actualSpinMoveOnPhysicalCollar (b i) (hb i) (t,F (t,x))=_
      rcases Finset.mem_insert.mp hj with e|hj
      · subst j
        rw [outer t x (fun k hk h=>Set.disjoint_left.mp (sep (show i≠k from fun e=>hi (e.symm ▸ hk))) hx h)]
      · have ne:i≠j:=fun e=>hi (e.symm ▸ hj)
        rw [inner t x j hj hx]
        exact (C i).actual_spin_moving_point_outside_the_collar_stays_fixed _ _ _ (fun a=>
          Set.disjoint_left.mp (sep ne) a ((C j).actual_spin_moving_point_remains_in_the_same_original_collar _ _ _ hx))
    · intro t x out
      change (C i).actualSpinMoveOnPhysicalCollar (b i) (hb i) (t,F (t,x))=x
      rw [outer t x (fun j hj=>out j (Finset.mem_insert_of_mem hj))]
      exact (C i).actual_spin_moving_point_outside_the_collar_stays_fixed _ _ _ (out i (Finset.mem_insert_self _ _))

theorem the_same_original_heterogeneous_log_collars_strongly_deform_onto_their_literal_finite_cut
    (C:∀i : ι,ActualTopologicalProductCollar X (Y i)) (b:ι→ℝ) (hb:∀i,(C i).lower<b i)
    (sep:Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) (J:Finset ι) :
    let K:=originalDistinctAngularEndCut C b J
    let inc:ContinuousMap K X:=⟨Subtype.val,continuous_subtype_val⟩
    ∃r:ContinuousMap X K,(∀y:K,r (inc y)=y) ∧
      ∃H:(ContinuousMap.id X).Homotopy (inc.comp r),∀t x,r (H (t,x))=r x := by
  classical
  intro K inc
  obtain ⟨F,fc,touch,off⟩:=actualDistinctEndMotion C b hb sep J
  have single (i:ι): (∀x,(C i).actualSpinMoveOnPhysicalCollar (b i) (hb i) (0,x)=x) ∧
      (∀x,(C i).actualSpinMoveOnPhysicalCollar (b i) (hb i) (1,x)=(C i).clampToCore (b i) (hb i) x) ∧
      ∀t x,(C i).clampToCore (b i) (hb i) ((C i).actualSpinMoveOnPhysicalCollar (b i) (hb i) (t,x))=
        (C i).clampToCore (b i) (hb i) x := by
    obtain ⟨M,atM,preserve⟩:=(C i).actual_spin_original_collar_deforms_to_its_true_cross_section_preserving_the_clipped_point (b i) (hb i)
    exact ⟨fun x=>(atM 0 x).symm.trans (M.map_zero_left x),fun x=>(atM 1 x).symm.trans (M.map_one_left x),
      fun t x=>(atM t x) ▸ preserve t x⟩
  have one (x:X) (i:ι) (hi:i∈J) (hx:x∈(C i).U) :
      F (1,x)=(C i).clampToCore (b i) (hb i) x := (touch 1 x i hi hx).trans ((single i).2.1 x)
  have into (x:X): F (1,x)∈K:=by
    intro j hj
    by_cases ex:∃i∈J,x∈(C i).U
    · obtain ⟨i,hi,hx⟩:=ex
      rw [one x i hi hx]
      by_cases e:i=j
      · subst j;exact (C i).clamp_lands_in_actual_truncation _ _ _
      · exact fun hy=>(Set.disjoint_left.mp (sep e) ((C i).clamp_on_collar_image _ _ hx) hy).elim
    · rw [off 1 x (fun i hi hx=>ex ⟨i,hi,hx⟩)]
      exact fun hy=>(ex ⟨j,hj,hy⟩).elim
  let r:ContinuousMap X K:=⟨fun x=>⟨F (1,x),into x⟩,(fc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have zero (x:X):F (0,x)=x:=by
    by_cases ex:∃i∈J,x∈(C i).U
    · obtain ⟨i,hi,hx⟩:=ex
      exact (touch 0 x i hi hx).trans ((single i).1 x)
    · exact off 0 x (fun i hi hx=>ex ⟨i,hi,hx⟩)
  let H:(ContinuousMap.id X).Homotopy (inc.comp r):={
    toFun:=F
    continuous_toFun:=fc
    map_zero_left:=zero
    map_one_left:=fun _=>rfl }
  refine ⟨r,?_,H,?_⟩
  · intro y
    apply Subtype.ext
    change F (1,y.val)=y.val
    by_cases ex:∃i∈J,y.val∈(C i).U
    · obtain ⟨i,hi,hy⟩:=ex
      exact (one _ i hi hy).trans ((C i).clamp_fixes_truncation _ _ (y.property i hi))
    · exact off 1 _ (fun i hi hy=>ex ⟨i,hi,hy⟩)
  · intro t x
    apply Subtype.ext
    change F (1,F (t,x))=F (1,x)
    by_cases ex:∃i∈J,x∈(C i).U
    · obtain ⟨i,hi,hx⟩:=ex
      rw [touch t x i hi hx,one x i hi hx,one _ i hi ((C i).actual_spin_moving_point_remains_in_the_same_original_collar _ _ t hx)]
      exact (single i).2.2 t x
    · rw [off t x (fun i hi hx=>ex ⟨i,hi,hx⟩)]

section
variable [T2Space X] [LocallyCompactSpace X] [ChartedSpace SpaceModel X] [SimplyConnectedSpace X]
variable {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}

theorem the_same_real_compact_cut_and_its_unreplaced_stable_boundary_frames_supply_the_original_smooth_marked_spin_lift_and_whole_ADM_frame
    (C : ∀i,ActualTopologicalProductCollar X (Y i)) (b : ι→ℝ)
    (hb : ∀ i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset ι)
    (compact : IsCompact (originalDistinctAngularEndCut C b J))
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p y,y∈(A.chart p).target → o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀ j k,A.metric p y j k=A.metric p y k j)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ADMpoint : X) :
    let K := originalDistinctAngularEndCut C b J
    let B := actualDistinctOriginalCutBoundary C b J
    let f : C(B,X) := ⟨fun x=>x.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
    (L : X→B→SpinRealMatrix) →
    (∀p,ContinuousOn (L p) (f ⁻¹' (A.chart p).source)) →
    (∀p x,f x∈(A.chart p).source→(L p x).transpose*L p x=1) →
    (∀p x,f x∈(A.chart p).source→(L p x).det=1) →
    (∀p q x,f x∈(A.chart p).source→f x∈(A.chart q).source→
      L q x=A.signedSpinRotation o p q (A.chart p (f x))*L p x) →
    ∃ S : ActualC30RMarkedSpinLift A,
      (∀p y,S.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame S (A.chart ADMpoint)) := by
  classical
  intro K B f L cont ortho det glue
  have hc := (every_actual_distinct_old_angular_boundary_class_generates_the_absolute_second_class_of_the_same_compact_cut_before_any_sphere_replacement
    C b hb sep J compact).2
  let inc : C(K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let j : C(B,K) := ⟨Subtype.val,continuous_subtype_val⟩
  have fj : inc.comp j=f := by apply ContinuousMap.ext; intro x; rfl
  obtain ⟨P⟩ := actual_original_complete_physical_atlas_supplies_its_genuine_singular_edge_and_triangle_choices
    (A:=A) (o:=o) unit sym pos diff
  let q := P.originalSingularSpinObstruction
  have closed (z : NativeChain X 3) : q (nativeDel3 X z)=0 :=
    P.the_original_singular_spin_obstruction_is_an_actual_mod_two_two_cocycle_on_all_genuine_tetrahedra unit sym pos diff z
  obtain ⟨a,qa⟩ := P.a_genuine_continuous_framed_map_into_the_same_actual_physical_atlas_pays_its_native_singular_obstruction_by_one_original_edge_cochain
    f L cont ortho det glue unit sym pos
  have Qa : q.comp (nativeChainPush f 2)=a.comp (nativeDel2 B) := by
    apply Finsupp.lhom_ext
    intro e v
    have E : Finsupp.single e v=v • nativeGenerator e := by simp [nativeGenerator,Finsupp.smul_single]
    rw [E,map_smul,map_smul]
    congr 1
    simpa only [LinearMap.comp_apply,nativeChainPush_on_generator] using qa e
  let qK := q.comp (nativeChainPush inc 2)
  have vanish : (nativeDel2 K).ker ≤ qK.ker := by
    intro z hz
    change nativeDel2 K z=0 at hz
    change qK z=0
    obtain ⟨v,w,vc,eq⟩ := hc z hz
    rw [eq,map_add]
    have e₁ : qK (nativeSubspacePush B 2 v)=0 := by
      change q (nativeChainPush inc 2 (nativeChainPush j 2 v))=0
      have h := LinearMap.congr_fun
        (actual_native_singular_chain_push_preserves_the_identical_continuous_composition inc j 2) v
      change nativeChainPush (inc.comp j) 2 v=nativeChainPush inc 2 (nativeChainPush j 2 v) at h
      rw [←h,fj]
      have h' := LinearMap.congr_fun Qa v
      change q (nativeChainPush f 2 v)=a (nativeDel2 B v) at h'
      rw [vc,map_zero] at h'
      exact h' 
    have e₂ : qK (nativeDel3 K w)=0 := by
      change q (nativeChainPush inc 2 (nativeDel3 K w))=0
      rw [←nativeDel3_push]
      exact closed _
    rw [e₁,e₂,add_zero]
  obtain ⟨aK,hK⟩ := EMClassification.Tod3.SpinObstructionPoly.linear_functional_coboundary_of_kills_cycles
    (nativeDel2 K) qK vanish
  obtain ⟨r,_,H,_⟩ := the_same_original_heterogeneous_log_collars_strongly_deform_onto_their_literal_finite_cut C b hb sep J
  obtain ⟨aX,hX⟩ := a_closed_native_singular_two_cochain_extends_its_actual_coboundary_along_the_same_original_retract
    inc r H q closed aK hK
  obtain ⟨S,read⟩ := the_actual_original_singular_spin_primitive_gives_one_smooth_marked_lift_of_the_entire_original_physical_frame_atlas
    P aX hX connected unit sym pos diff
  exact ⟨S,read,the_same_smooth_marked_spin_lift_has_its_whole_original_uncut_ADM_frame_with_no_overlap_connectedness_premise
    S ADMpoint read unit sym pos⟩
end

#print axioms the_same_original_heterogeneous_log_collars_strongly_deform_onto_their_literal_finite_cut
#print axioms the_same_real_compact_cut_and_its_unreplaced_stable_boundary_frames_supply_the_original_smooth_marked_spin_lift_and_whole_ADM_frame
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
