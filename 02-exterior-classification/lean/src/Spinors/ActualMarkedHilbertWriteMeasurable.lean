import integration_tod3.SpinActualMarkedHilbertMeasurable

/-! Transfer a measurable Hilbert representative to each actual
native spin chart. The only changes are genuine unitary lift
functions on countably many measurable pieces of the same atlas. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem actual_measurable_from_countable_restrictions
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (U : ℕ→Set X)
    (num : ∀ n,MeasurableSet (U n)) (cover : ∀ x,∃ n,x∈U n) (f : X→Y)
    (loc : ∀ n,Measurable (fun x : U n=>f x.val)) :
    Measurable f := by
  intro t ht
  have E : f ⁻¹' t=⋃ n,((Subtype.val : U n→X) '' ((fun x : U n=>f x.val) ⁻¹' t)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := cover x
      exact mem_iUnion.mpr ⟨i,⟨⟨x,hi⟩,hx,rfl⟩⟩
    · intro hx
      obtain ⟨i,⟨z,hz,rfl⟩⟩ := mem_iUnion.mp hx
      exact hz
  rw [E]
  exact MeasurableSet.iUnion (fun n=>
    ((MeasurableEmbedding.subtype_coe (num n)).measurableSet_image).mpr (ht.preimage (loc n)))

theorem actual_spinOfHilbert_continuous : Continuous actualSpinOfHilbert := by
  rw [continuous_iff_continuousAt]
  intro z
  apply continuousAt_pi.mpr
  intro a
  have C (i : Fin 4) : Continuous (fun v : ActualSpinHilbert=>v i) :=
    (continuous_apply i).comp (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 4)).continuous
  have H (i j : Fin 4) : Continuous (fun v : ActualSpinHilbert=>(v i:ℂ)+(v j:ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp (C i)).add ((Complex.continuous_ofReal.comp (C j)).mul continuous_const)
  fin_cases a
  · change ContinuousAt (fun v : ActualSpinHilbert=>actualSpinOfHilbert v 0) z
    have k : (fun v : ActualSpinHilbert=>actualSpinOfHilbert v 0)=
        (fun v =>(v 0:ℂ)+(v 1:ℂ)*Complex.I) := funext (fun v=>(Complex.re_add_im (actualSpinOfHilbert v 0)).symm)
    rw [k]
    exact (H 0 1).continuousAt
  · change ContinuousAt (fun v : ActualSpinHilbert=>actualSpinOfHilbert v 1) z
    have k : (fun v : ActualSpinHilbert=>actualSpinOfHilbert v 1)=
        (fun v =>(v 2:ℂ)+(v 3:ℂ)*Complex.I) := funext (fun v=>(Complex.re_add_im (actualSpinOfHilbert v 1)).symm)
    rw [k]
    exact (H 2 3).continuousAt

theorem actual_native_spin_quaternion_action_continuous :
    Continuous (fun a : NativeSpinQuaternion×Spin=>nativeSpinQAction a.1 a.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply continuousAt_pi.mpr
  intro a
  let Y := NativeSpinQuaternion×Spin
  let C (i : Ix3) : Tangent→L[ℝ]ℝ := ContinuousLinearMap.proj i
  let S (i : Fin 2) : Spin→L[ℝ]ℂ := ContinuousLinearMap.proj i
  have c0 : ContDiffOn ℝ ∞ (fun z : Y=>z.1.1) univ := (contDiff_fst.comp contDiff_fst).contDiffOn
  have cv (i : Ix3) : ContDiffOn ℝ ∞ (fun z : Y=>z.1.2 i) univ :=
    ((C i).contDiff.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  have cs (i : Fin 2) : ContDiffOn ℝ ∞ (fun z : Y=>z.2 i) univ :=
    ((S i).contDiff.comp contDiff_snd).contDiffOn
  exact ((contDiffOn_univ.mp (actual_native_spin_quaternion_action_is_smooth Prod.fst Prod.snd c0 cv cs a)).continuous).continuousAt

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {A : ActualSpatialMetricAtlas M}

namespace ActualC30RMarkedSpinLift

omit [BorelSpace M] [MeasurableSpace M] in
theorem actual_marked_lift_continuous_on_physical_overlap (F : ActualC30RMarkedSpinLift A) (p q : M) :
    ContinuousOn (F.lift p q) ((A.chart p).source∩(A.chart q).source) := by
  let e := A.chart p
  let U := A.spinOverlap p q
  have L : ContinuousOn (F.writtenLift p q) U := by
    intro z hz
    have near := U.isOpen.mem_nhds hz
    have h0 := ((F.smoothScalar p q z hz).contDiffAt near).continuousAt
    have hv a := ((F.smoothVector p q a z hz).contDiffAt near).continuousAt
    exact (h0.prodMk (continuousAt_pi.mpr hv)).continuousWithinAt
  have maps (x : M) (hx : x∈e.source∩(A.chart q).source) : e x∈(U : Set SpaceModel) := by
    refine ⟨e.map_source hx.1,?_⟩
    change e.symm (e x)∈(A.chart q).source
    rw [e.left_inv hx.1]
    exact hx.2
  exact (L.comp (e.continuousOn.mono inter_subset_left) maps).congr (fun x hx=>by
    change F.lift p q x=F.lift p q (e.symm (e x))
    rw [e.left_inv hx.1])

end ActualC30RMarkedSpinLift

namespace ActualSpinBorelPartition

theorem writeHilbert_reads_measurable_on_actual_source
    (B : ActualSpinBorelPartition A) (F : ActualC30RMarkedSpinLift A)
    (v : M→ActualSpinHilbert) (vm : Measurable v) (p : M) :
    Measurable (fun x : (A.chart p).source=>F.read ⟨p,x.property⟩ (B.writeHilbert F v x.val)) := by
  let X := (A.chart p).source
  let U := fun n=>((Subtype.val : X→M) ⁻¹' B.piece n)
  let w := fun x : X=>F.read ⟨p,x.property⟩ (B.writeHilbert F v x.val)
  have Um (n : ℕ) : MeasurableSet (U n) := (B.measurablePiece n).preimage measurable_subtype_coe
  have cov (x : X) : ∃ n,x∈U n := ⟨B.index x.val,B.belongs_to_index x.val⟩
  apply actual_measurable_from_countable_restrictions U Um cov w
  intro n
  let L := fun x : U n=>F.lift (B.p n) p x.val.val
  let v' := fun x : U n=>actualSpinOfHilbert (v x.val.val)
  have LC : Continuous L := by
    let On := (A.chart (B.p n)).source∩(A.chart p).source
    let a : U n→On := fun x=>⟨x.val.val,⟨B.inside n x.property,x.val.property⟩⟩
    have C : Continuous fun x : U n=>x.val.val := continuous_subtype_val.comp continuous_subtype_val
    have ac : Continuous a := C.subtype_mk _
    exact (continuousOn_iff_continuous_domRestrict.mp
      (F.actual_marked_lift_continuous_on_physical_overlap (B.p n) p)).comp ac
  have vM : Measurable v' := actual_spinOfHilbert_continuous.measurable.comp
    (vm.comp (measurable_subtype_coe.comp measurable_subtype_coe))
  have R : Measurable (fun x : U n=>nativeSpinQAction (L x) (v' x)) :=
    actual_native_spin_quaternion_action_continuous.measurable.comp (LC.measurable.prodMk vM)
  have E : (fun x : U n=>w x.val)=(fun x : U n=>nativeSpinQAction (L x) (v' x)) := by
    funext x
    have C : B.chosenChart x.val.val=
        (⟨B.p n,B.inside n x.property⟩ : ActualC30RMarkedSpinLift.WrittenChart A x.val.val) :=
      Subtype.ext (congrArg B.p (B.index_of_belongs x.property))
    unfold w writeHilbert
    rw [C]
    rfl
  exact E.symm ▸ R

theorem writeHilbert_writtenSection_measurable_on_actual_target
    (B : ActualSpinBorelPartition A) (F : ActualC30RMarkedSpinLift A)
    (v : M→ActualSpinHilbert) (vm : Measurable v) (p : M) :
    Measurable (fun y : (A.chart p).target=>F.writtenSection (B.writeHilbert F v) p y.val) := by
  let e := A.chart p
  let f : e.target→e.source := fun y=>⟨e.symm y.val,e.map_target y.property⟩
  have fc : Continuous f := ((continuousOn_iff_continuous_domRestrict.mp e.symm.continuousOn)).subtype_mk _
  have C := (B.writeHilbert_reads_measurable_on_actual_source F v vm p).comp fc.measurable
  have E : (fun y : e.target=>F.writtenSection (B.writeHilbert F v) p y.val)=
      (fun y : e.target=>F.read ⟨p,(f y).property⟩ (B.writeHilbert F v (f y).val)) := by
    funext y
    unfold ActualC30RMarkedSpinLift.writtenSection
    rw [dite_eq_left y.property]
  rw [E]
  exact C

#print axioms writeHilbert_reads_measurable_on_actual_source
#print axioms writeHilbert_writtenSection_measurable_on_actual_target
end ActualSpinBorelPartition
end
end EMClassification.Tod3.SpinClifford