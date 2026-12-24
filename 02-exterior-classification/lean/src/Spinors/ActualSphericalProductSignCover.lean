import integration_tod3.SpinActualSphericalSignCover
import integration_tod3.SpinActualTopologicalCollarClamp
import DOC_ACTUAL_UNIT_SPHERE_LIFT_R2
import Mathlib.Analysis.Convex.Basic

/-! The sign obstruction on a genuine spherical collar is degree one.
The original real two-sphere lifting theorem plus contraction in the
actual radial interval gives a section of the discrete sign cover.
In particular no extra global Spin lift, simple connectivity axiom for
the collar, or theorem about a synthetic sphere is needed here. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000

universe u

theorem actual_seam_signs_gauge_off_from_physical_cover_sections
    {B : Type u} [TopologicalSpace B] (A : ActualSignCocycleCover B) (b : B)
    (canLift : ∀ {E : Type u} [TopologicalSpace E] (f : E→B),IsCoveringMap f →
      ∀ e : E,f e=b→∃ s : C(B,E),f ∘ s=id) :
    ∃ a : B→B→ZMod 2,
      (∀ i x,x∈A.U i→a i=ᶠ[𝓝 x] fun _=>a i x) ∧
      ∀ i j x,x∈A.U i ∩ A.U j→a j x-a i x=A.sign i j x := by
  let D := ULift.{0} (ZMod 2)
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let τ (i j x : B) (d : D) : D := ULift.up (d.down+A.sign i j x)
  have cont (i j : B) : ContinuousOn (fun z : B×D=>τ i j z.1 z.2)
      ((A.U i ∩ A.U j) ×ˢ univ) := by
    intro z hz
    have u := (A.localSign i j z.1 hz.1).comp_tendsto
      (continuous_fst.continuousAt : ContinuousAt (fun y : B×D=>y.1) z)
    have v := (continuous_snd.continuousAt : ContinuousAt (fun y : B×D=>y.2) z).eventually
      ((isOpen_discrete {z.2}).mem_nhds (by simp))
    have t : (fun y : B×D=>τ i j y.1 y.2)=ᶠ[𝓝 z] fun _=>τ i j z.1 z.2 := by
      filter_upwards [u,v] with y hy hz
      change A.sign i j y.1=A.sign i j z.1 at hy
      change y.2=z.2 at hz
      unfold τ
      rw [hy,hz]
    exact (show ContinuousAt (fun y : B×D=>τ i j y.1 y.2) z from
      tendsto_const_nhds.congr' t.symm).continuousWithinAt
  let Z : FiberBundleCore B B D :=
    { baseSet := A.U
      isOpen_baseSet := A.open_U
      indexAt := id
      mem_baseSet_at := A.mem_U
      coordChange := τ
      coordChange_self := by
        intro i x hx d
        change ULift.up (d.down + A.sign i i x)=d
        rw [A.self i x hx,add_zero]
      continuousOn_coordChange := cont
      coordChange_comp := by
        intro i j k x hx d
        change ULift.up (d.down+A.sign i j x+A.sign j k x)=ULift.up (d.down+A.sign i k x)
        congr 1
        have V : x∈A.U i ∩ A.U j ∩ A.U k := hx
        rw [add_assoc,A.cycle i j k x V.1.1 V.1.2 V.2] }
  have cover : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap (fun x=>⟨Z.localTriv x,A.mem_U x⟩)
  let z₀ : Z.TotalSpace := ⟨b,ULift.up 0⟩
  obtain ⟨S,proj⟩ := canLift Z.proj cover z₀ rfl
  have sz (x : B) : (S x).1=x := congrFun proj x
  let a (i x : B) := ((Z.localTriv i) (S x)).2.down
  have read (i x : B) : a i x=(S x).2.down+A.sign x i x := by
    change (S x).2.down+A.sign (S x).1 i (S x).1=_
    rw [sz]
  refine ⟨a,?_,?_⟩
  · intro i x hx
    let e := Z.localTriv i
    have ex : S x∈e.source := by
      rw [e.source_eq]
      change (S x).1∈A.U i
      rwa [sz]
    have c : ContinuousAt (fun y=>(e (S y)).2) x := continuous_snd.continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds ex)).comp S.continuous.continuousAt)
    have d : {(e (S x)).2}∈𝓝 (e (S x)).2 := (isOpen_discrete _).mem_nhds (by simp)
    filter_upwards [c.eventually d] with y hy
    exact congrArg ULift.down hy
  · intro i j x hx
    rw [read i x,read j x,←A.cycle x i j x (A.mem_U x) hx.1 hx.2]
    abel



theorem actual_cover_has_section_on_real_spherical_cylinder
    {B E : Type u} [TopologicalSpace B] [TopologicalSpace E]
    {J : Set ℝ} (Jc : Convex ℝ J) (j : B ≃ₜ J×ActualEndUnitSphere)
    (f : E→B) (cov : IsCoveringMap f) (e : E) :
    ∃ L : C(B,E),f ∘ L=id := by
  let b := f e
  let r := (j b).1
  let θ := (j b).2
  let axis := fun p : ActualEndUnitSphere=>j.symm (r,p)
  have Axis : Continuous axis := j.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have base : f e=axis θ := (j.symm_apply_apply b).symm
  obtain ⟨a,ac,af,_⟩ := actualCover_unit_sphere_lift f cov axis Axis θ e base
  let start : C(B,E) := ⟨fun z=>a (j z).2, ac.comp (continuous_snd.comp j.continuous)⟩
  let c := fun z : unitInterval×B=>(1-(z.1:ℝ))*r.val+(z.1:ℝ)*(j z.2).1.val
  have cJ (z : unitInterval×B) : c z∈J := by
    have v := Jc r.property (j z.2).1.property (sub_nonneg.mpr z.1.property.2) z.1.property.1
      (sub_add_cancel 1 (z.1:ℝ))
    exact v
  have cC : Continuous c := by
    have t := continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : unitInterval×B→unitInterval))
    have v : Continuous (fun z : unitInterval×B=>(j z.2).1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp (j.continuous.comp
        (continuous_snd : Continuous (Prod.snd : unitInterval×B→B))))
    exact ((continuous_const.sub t).mul continuous_const).add (t.mul v)
  let H : C(unitInterval×B,B) :=
    ⟨fun z=>j.symm (⟨c z,cJ z⟩,(j z.2).2),
      j.symm.continuous.comp ((cC.subtype_mk cJ).prodMk (continuous_snd.comp (j.continuous.comp continuous_snd)))⟩
  have H0 (z : B) : H (0,z)=f (start z) := by
    change j.symm (⟨c (0,z),cJ (0,z)⟩,(j z).2)=f (a (j z).2)
    have E : (⟨c (0,z),cJ (0,z)⟩ : J)=r := Subtype.ext (by simp [c])
    rw [E]
    exact (congrFun af (j z).2).symm
  have H1 (z : B) : H (1,z)=z := by
    change j.symm (⟨c (1,z),cJ (1,z)⟩,(j z).2)=z
    have E : (⟨c (1,z),cJ (1,z)⟩ : J)=(j z).1 := Subtype.ext (by simp [c])
    rw [E]
    exact j.symm_apply_apply z
  let H' := cov.liftHomotopy H start H0
  refine ⟨⟨fun z=>H' (1,z),H'.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  funext z
  exact (congrFun (cov.liftHomotopy_lifts H start H0) (1,z)).trans (H1 z)

theorem actual_spherical_product_collar_signs_gauge_off
    {B : Type u} [TopologicalSpace B] {J : Set ℝ}
    (inside : Convex ℝ J) (physical : B ≃ₜ J×ActualEndUnitSphere)
    (A : ActualSignCocycleCover B) (b : B) :
    ∃ a : B→B→ZMod 2,
      (∀ i x,x∈A.U i→a i=ᶠ[𝓝 x] fun _=>a i x) ∧
      ∀ i j x,x∈A.U i ∩ A.U j→a j x-a i x=A.sign i j x :=
  actual_seam_signs_gauge_off_from_physical_cover_sections A b
    (fun f cov e _=>actual_cover_has_section_on_real_spherical_cylinder inside physical f cov e)

theorem ActualTopologicalProductCollar.actual_same_spherical_spin_seam_signs_gauge_off
    {X : Type u} [TopologicalSpace X] (C : ActualTopologicalProductCollar X ActualEndUnitSphere)
    (A : ActualSignCocycleCover C.U) (b : C.U) :
    ∃ a : C.U→C.U→ZMod 2,
      (∀ i x,x∈A.U i→a i=ᶠ[𝓝 x] fun _=>a i x) ∧
      ∀ i j x,x∈A.U i ∩ A.U j→a j x-a i x=A.sign i j x := by
  let swap : (ActualEndUnitSphere×Ioi C.lower)≃ₜ(Ioi C.lower×ActualEndUnitSphere) :=
    { toEquiv := Equiv.prodComm _ _
      continuous_toFun := continuous_swap
      continuous_invFun := continuous_swap }
  exact actual_spherical_product_collar_signs_gauge_off (convex_Ioi C.lower)
    (C.coordinates.trans swap) A b

#print axioms ActualTopologicalProductCollar.actual_same_spherical_spin_seam_signs_gauge_off
#print axioms actual_seam_signs_gauge_off_from_physical_cover_sections
#print axioms actual_cover_has_section_on_real_spherical_cylinder
#print axioms actual_spherical_product_collar_signs_gauge_off
end
end EMClassification.Tod3.SpinObstruction
