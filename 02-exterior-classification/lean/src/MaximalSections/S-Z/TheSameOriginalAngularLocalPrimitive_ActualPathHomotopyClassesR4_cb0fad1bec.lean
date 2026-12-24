import TOD4_GLOBAL_PRIMITIVE_GERMS_R3
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linarith

namespace EMClassification.Tod4
open Set Filter Function Topology Bundle
open scoped Topology unitInterval
noncomputable section
set_option autoImplicit false

private structure AngularPrimitiveOffset where
  value : ℝ

private theorem AngularPrimitiveOffset.eq_of_value_eq {a b : AngularPrimitiveOffset} (h : a.value=b.value) : a=b := by
  cases a; cases b
  congr

local instance : TopologicalSpace AngularPrimitiveOffset := ⊥
local instance : DiscreteTopology AngularPrimitiveOffset := ⟨rfl⟩

private def actualAngularPrimitiveFiber {C : Type*} [TopologicalSpace C]
    (A : LocalPrimitiveCover C) : FiberBundleCore C C AngularPrimitiveOffset where
  baseSet := A.U
  isOpen_baseSet := A.open_U
  indexAt := id
  mem_baseSet_at := A.mem_U
  coordChange := fun i j x c=>⟨c.value+(A.p i x-A.p j x)⟩
  coordChange_self := by intro i x _ c;cases c;simp
  continuousOn_coordChange := by
    intro i j z hz
    have hbase := (A.transition i j z.1 hz.1).comp_tendsto
      (continuous_fst.continuousAt : ContinuousAt (fun y : C×AngularPrimitiveOffset=>y.1) z)
    have hpt : {z.2}∈𝓝 z.2 := (isOpen_discrete _).mem_nhds (by simp)
    have hd := (continuous_snd.continuousAt :
      ContinuousAt (fun y : C×AngularPrimitiveOffset=>y.2) z).eventually hpt
    have H : (fun y : C×AngularPrimitiveOffset=>
         (⟨y.2.value+(A.p i y.1-A.p j y.1)⟩ : AngularPrimitiveOffset))=ᶠ[𝓝 z]
         fun _=>⟨z.2.value+(A.p i z.1-A.p j z.1)⟩ := by
      filter_upwards [hbase,hd] with y Y C
      change A.p i y.1-A.p j y.1=A.p i z.1-A.p j z.1 at Y
      change y.2=z.2 at C
      rw [Y,C]
    exact (show ContinuousAt _ z from tendsto_const_nhds.congr' H.symm).continuousWithinAt
  coordChange_comp := by
    intro i j k x _ c
    change (⟨c.value+(A.p i x-A.p j x)+(A.p j x-A.p k x)⟩ : AngularPrimitiveOffset)=
      ⟨c.value+(A.p i x-A.p k x)⟩
    congr 1
    ring

/-- The increment is a real affine displacement of the actual local
primitive across an actual homotopy class of paths. The last field
retains the *same* local real primitives on the lifted interval,
not just a group homomorphism assigned to abstract loops. -/
structure C30RActualAngularPathIntegral {C : Type*} [TopologicalSpace C] (A : LocalPrimitiveCover C) where
  increment : ∀ {x y : C},Path.Homotopic.Quotient x y→ℝ
  refl : ∀ x,increment (Path.Homotopic.Quotient.refl x)=0
  trans : ∀ {x y z : C} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
    increment (p.trans q)=increment p+increment q
  localRead : ∀ {x y : C} (p : Path x y),
    ∃ v : unitInterval→ℝ,
      v 1-v 0=increment (Path.Homotopic.Quotient.mk p) ∧
      ∀ i t,p t∈A.U i→
        (fun u=>v u-A.p i (p u))=ᶠ[𝓝 t] fun _=>v t-A.p i (p t)

theorem c30rTod5_an_actual_angular_path_integral_reads_one_original_local_primitive_on_any_path_staying_in_that_room
    {C : Type*} [TopologicalSpace C] {A : LocalPrimitiveCover C} (J : C30RActualAngularPathIntegral A)
    {x y : C} (p : Path x y) (i : C) (room : ∀ t : unitInterval,p t∈A.U i) :
    J.increment (Path.Homotopic.Quotient.mk p)=A.p i y-A.p i x := by
  obtain ⟨v,E,L⟩ := J.localRead p
  let g := fun t : unitInterval=>v t-A.p i (p t)
  have K : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).mpr (fun t=>L i t (room t))
  have H := K.apply_eq_of_preconnectedSpace 1 0
  change v 1-A.p i (p 1)=v 0-A.p i (p 0) at H
  rw [p.target,p.source] at H
  linarith only [E,H]

/-- Lift genuine homotopy classes in the discrete affine primitive
cover with exactly the old transition constants. Translation in
the real fibre commutes with true lifting, which is why the actual
real increment is additive under physical concatenation. -/
theorem c30rTod5_the_same_original_local_primitive_cover_owns_an_additive_real_path_integral_before_any_global_primitive_or_simply_connectedness
    {C : Type*} [TopologicalSpace C] (A : LocalPrimitiveCover C) :
    Nonempty (C30RActualAngularPathIntegral A) := by
  let Z := actualAngularPrimitiveFiber A
  have cov : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap (fun x=>⟨Z.localTriv x,A.mem_U x⟩)
  let val := fun z : Z.TotalSpace=>A.p z.1 z.1+z.2.value
  let shift (c : ℝ) (z : Z.TotalSpace) : Z.TotalSpace := ⟨z.1,⟨c+z.2.value⟩⟩
  have readShift (c : ℝ) (z : Z.TotalSpace) : val (shift c z)=c+val z := by
    change A.p z.1 z.1+(c+z.2.value)=c+(A.p z.1 z.1+z.2.value)
    ring
  have coord (i : C) (z : Z.TotalSpace) :
      (Z.localTriv i z).2.value=val z-A.p i z.1 := by
    change z.2.value+(A.p z.1 z.1-A.p i z.1)=A.p z.1 z.1+z.2.value-A.p i z.1
    ring
  have shiftContinuous (c : ℝ) : Continuous (shift c) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let e := Z.localTriv z.1
    have src : z∈e.source := by
      rw [e.source_eq]
      exact A.mem_U z.1
    have S' : shift c z∈e.source := by
      rw [e.source_eq]
      exact A.mem_U z.1
    apply (e.tendsto_nhds_iff S').2
    refine ⟨cov.continuous.continuousAt,?_⟩
    let trans : AngularPrimitiveOffset→AngularPrimitiveOffset := fun d=>⟨c+d.value⟩
    have T : ContinuousAt trans (e z).2 := (continuous_of_discreteTopology (f:=trans)).continuousAt
    have C : ContinuousAt (fun w=> (e w).2) z :=
      continuous_snd.continuousAt.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds src))
    have Eq : (fun w : Z.TotalSpace=>(e (shift c w)).2)=fun w=>trans (e w).2 := by
      funext w
      apply AngularPrimitiveOffset.eq_of_value_eq
      change (Z.localTriv z.1 (shift c w)).2.value=c+(Z.localTriv z.1 w).2.value
      rw [coord,coord,readShift]
      change c+val w-A.p z.1 w.1=c+(val w-A.p z.1 w.1)
      ring
    have EqAt : (e (shift c z)).2=trans (e z).2 := congrFun Eq z
    rw [Eq,EqAt]
    have D : ContinuousAt (trans ∘ (fun w : Z.TotalSpace=>(e w).2)) z :=
      T.comp (f := fun w : Z.TotalSpace=>(e w).2) C
    exact D.tendsto
  let start (x : C) : Z.proj ⁻¹' {x} := ⟨⟨x,⟨-A.p x x⟩⟩,rfl⟩
  have startVal (x : C) : val (start x).val=0 := by
    change A.p x x+(-A.p x x)=0
    ring
  let onFiber (x : C) (c : ℝ) (e : Z.proj ⁻¹' {x}) : Z.proj ⁻¹' {x} :=
    ⟨shift c e.val,e.property⟩
  have equivariant {x y : C} (γ : Path.Homotopic.Quotient x y) (c : ℝ) (e : Z.proj ⁻¹' {x}) :
      cov.monodromy γ (onFiber x c e)=onFiber y c (cov.monodromy γ e) := by
    obtain ⟨p⟩ := γ
    let P := cov.liftPath p e.val (p.source.trans e.property.symm)
    let P' := cov.liftPath p (shift c e.val) (p.source.trans e.property.symm)
    have E : (fun t : unitInterval=>shift c (P t))=P' := by
      refine (cov.eq_liftPath_iff (γ:=p.toContinuousMap) (e:=shift c e.val) (γ_0:=p.source.trans e.property.symm)).2 ⟨(shiftContinuous c).comp P.continuous,?_,?_⟩
      · exact cov.liftPath_lifts p e.val (p.source.trans e.property.symm)
      · rw [show P 0=e.val from cov.liftPath_zero p e.val (p.source.trans e.property.symm)]
    exact Subtype.ext (congrFun E 1).symm
  have sameStart {x : C} (e : Z.proj ⁻¹' {x}) : onFiber x (val e.val) (start x)=e := by
    apply Subtype.ext
    have E : e.val.1=x := e.property
    rcases e with ⟨⟨b,⟨r⟩⟩,Eb⟩
    change b=x at E
    subst b
    change (⟨x,⟨(A.p x x+r)+(-A.p x x)⟩⟩ : Z.TotalSpace)=⟨x,⟨r⟩⟩
    congr 2
    ring
  let a {x y : C} (γ : Path.Homotopic.Quotient x y) : ℝ := val (cov.monodromy γ (start x)).val
  refine ⟨⟨@a,?_,?_,?_⟩⟩
  · intro x
    change val (cov.monodromy (Path.Homotopic.Quotient.refl x) (start x)).val=0
    rw [cov.monodromy_refl]
    exact startVal x
  · intro x y z p q
    change val (cov.monodromy (p.trans q) (start x)).val=
      val (cov.monodromy p (start x)).val+val (cov.monodromy q (start y)).val
    rw [cov.monodromy_trans_apply]
    let f := cov.monodromy p (start x)
    have h : cov.monodromy q f=onFiber z (val f.val) (cov.monodromy q (start y)) := by
      rw [←equivariant q (val f.val) (start y),sameStart f]
    change val (cov.monodromy q f).val=_
    rw [h]
    exact readShift (val f.val) (cov.monodromy q (start y)).val
  · intro x y p
    let L := cov.liftPath p (start x).val p.source
    have proj (t : unitInterval) : (L t).1=p t :=
      congrFun (cov.liftPath_lifts p (start x).val p.source) t
    refine ⟨fun t=>val (L t),?_,?_⟩
    · have v₀ : L 0=(start x).val := cov.liftPath_zero p (start x).val p.source
      change val (L 1)-val (L 0)=val (L 1)
      rw [v₀,startVal,sub_zero]
    · intro i t H
      let E := Z.localTriv i
      have S : L t∈E.source := by
        rw [E.source_eq]
        change (L t).1∈A.U i
        rw [proj t]
        exact H
      have C : ContinuousAt (fun u : unitInterval=>(E (L u)).2) t :=
        continuous_snd.continuousAt.comp ((E.continuousOn.continuousAt (E.open_source.mem_nhds S)).comp L.continuous.continuousAt)
      have fixed : {(E (L t)).2}∈𝓝 (E (L t)).2 := (isOpen_discrete _).mem_nhds (by simp)
      filter_upwards [C.eventually fixed] with u U
      have R := congrArg AngularPrimitiveOffset.value (show (E (L u)).2=(E (L t)).2 from U)
      simpa only [E,coord,proj] using R

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_local_primitive_cover_owns_an_additive_real_path_integral_before_any_global_primitive_or_simply_connectedness
#print axioms EMClassification.Tod4.c30rTod5_an_actual_angular_path_integral_reads_one_original_local_primitive_on_any_path_staying_in_that_room