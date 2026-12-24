import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! C30R L4829-4836, the seam part of the spin argument:
on a simply connected physical collar any sign difference of two
actual lifts is gauged off, by building and splitting the genuine
discrete double cover. This is the degree-one statement, not the
degree-two existence of the two starting spin structures. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter
open scoped Topology
noncomputable section

structure ActualSignCocycleCover (B : Type*) [TopologicalSpace B] where
  U : B→Set B
  open_U : ∀ i,IsOpen (U i)
  mem_U : ∀ i,i∈U i
  sign : B→B→B→ZMod 2
  localSign : ∀ i j x,x∈U i ∩ U j→
    sign i j=ᶠ[𝓝 x] fun _=>sign i j x
  self : ∀ i x,x∈U i→sign i i x=0
  cycle : ∀ i j k x,x∈U i→x∈U j→x∈U k→
    sign i j x+sign j k x=sign i k x

theorem actual_spherical_seam_signs_gauge_off
    {B : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
    (A : ActualSignCocycleCover B) (b : B) :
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
  obtain ⟨S,⟨_,proj⟩,_⟩ := cover.existsUnique_continuousMap_lifts (ContinuousMap.id B) b z₀ rfl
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

#print axioms actual_spherical_seam_signs_gauge_off
end
end EMClassification.Tod3.SpinObstruction
