import integration_tod3.SpinActualPhysicalCollarHeightClampGivesAStrongDeformationOnEveryOriginalEnd

/-! Move down all original collars simultaneously, keeping the actual
clipped point throughout. Distinct written end collars are disjoint;
hence although the recursion composes the physical maps, at any point
only its own collar can move it. Includes zero, one or many ends. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function
open scoped Topology unitInterval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {X Y ι:Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem actual_spin_simultaneous_original_end_motion_uses_only_the_label_of_the_point
    (C:ι→ActualTopologicalProductCollar X Y) (b:ι→ℝ) (hb:∀i,(C i).lower<b i)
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

def actualSpinOriginalSimultaneousCutoffPoint
    (C:ι→ActualTopologicalProductCollar X Y) (b:ι→ℝ) (hb:∀i,(C i).lower<b i) (J:Finset ι) (x:X) : X:=by
  classical
  exact if e:∃i∈J,x∈(C i).U then (C e.choose).clampToCore (b e.choose) (hb e.choose) x else x

theorem actual_spin_finite_original_physical_collars_strongly_retract_to_the_same_marked_core_point
    (C:ι→ActualTopologicalProductCollar X Y) (b:ι→ℝ) (hb:∀i,(C i).lower<b i)
    (sep:Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) (J:Finset ι) :
    let K:=actualCollarTruncationCore C b J
    let inc:ContinuousMap K X:=⟨Subtype.val,continuous_subtype_val⟩
    ∃r:ContinuousMap X K,(∀x,(r x).val=actualSpinOriginalSimultaneousCutoffPoint C b hb J x) ∧ (∀y:K,r (inc y)=y) ∧
      ∃H:(ContinuousMap.id X).Homotopy (inc.comp r),∀t x,r (H (t,x))=r x := by
  classical
  intro K inc
  obtain ⟨F,fc,touch,off⟩:=actual_spin_simultaneous_original_end_motion_uses_only_the_label_of_the_point C b hb sep J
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
  refine ⟨r,?_,?_,H,?_⟩
  · intro x
    change F (1,x)=_
    unfold actualSpinOriginalSimultaneousCutoffPoint
    split
    next e => exact one x e.choose e.choose_spec.1 e.choose_spec.2
    next ne => exact off 1 x (fun i hi hx=>ne ⟨i,hi,hx⟩)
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

#print axioms actual_spin_simultaneous_original_end_motion_uses_only_the_label_of_the_point
#print axioms actual_spin_finite_original_physical_collars_strongly_retract_to_the_same_marked_core_point
end
end EMClassification.Tod3.SpinObstruction