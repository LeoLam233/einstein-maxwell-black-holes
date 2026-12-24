import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.ZMod.Basic

/-! Native simply connected cover for a discrete local intersection
charge. In the finite dual comparison the fibre is ZMod 2. The
topological transport is a true covering lift; it is not an axiom
that an arbitrary combinatorial face circuit is contractible. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

structure ActualDiscreteOverlapCharge (B C : Type*) [TopologicalSpace B] [AddCommGroup C] where
  U : B→Set B
  open_U : ∀ i,IsOpen (U i)
  mem_U : ∀ i,i∈U i
  edge : B→B→B→C
  reflexive : ∀ i x,x∈U i→edge i i x=0
  continuousGerm : ∀ i j x,x∈U i∩U j→edge i j=ᶠ[𝓝 x](fun _=>edge i j x)
  cocycle : ∀ i j k x,x∈U i ∩ U j ∩ U k→edge i j x+edge j k x=edge i k x

theorem ActualDiscreteOverlapCharge.actual_global_trivialization
    {B C : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
    [AddCommGroup C] (A : ActualDiscreteOverlapCharge B C) (b : B) :
    ∃ q : B→B→C,
      (∀ i x,x∈A.U i→q i=ᶠ[𝓝 x](fun _=>q i x)) ∧
      (∀ i j x,x∈A.U i∩A.U j→q j x=q i x+A.edge i j x) := by
  let D := ULift.{0} C
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let τ (i j x : B) (c : D) : D := ULift.up (c.down+A.edge i j x)
  have hc (i j : B) : ContinuousOn (fun z : B×D=>τ i j z.1 z.2)
      ((A.U i∩A.U j) ×ˢ univ) := by
    intro z hz
    have base := (A.continuousGerm i j z.1 hz.1).comp_tendsto
      (continuous_fst.continuousAt : ContinuousAt (fun y : B×D=>y.1) z)
    have target : {z.2}∈𝓝 z.2 := (isOpen_discrete _).mem_nhds (by simp)
    have close := (continuous_snd.continuousAt :
      ContinuousAt (fun y : B×D=>y.2) z).eventually target
    have e : (fun y : B×D=>τ i j y.1 y.2)=ᶠ[𝓝 z](fun _=>τ i j z.1 z.2) := by
      filter_upwards [base,close] with y hy hz
      change A.edge i j y.1=A.edge i j z.1 at hy
      change y.2=z.2 at hz
      unfold τ
      rw [hy,hz]
    exact (show ContinuousAt (fun y : B×D=>τ i j y.1 y.2) z from
      tendsto_const_nhds.congr' e.symm).continuousWithinAt
  let Z : FiberBundleCore B B D :=
    { baseSet := A.U
      isOpen_baseSet := A.open_U
      indexAt := id
      mem_baseSet_at := A.mem_U
      coordChange := τ
      coordChange_self := by intro i x hi c; cases c; simp [τ,A.reflexive i x hi]
      continuousOn_coordChange := hc
      coordChange_comp := by
        intro i j k x hx c
        change ULift.up (c.down+A.edge i j x+A.edge j k x)=
          ULift.up (c.down+A.edge i k x)
        rw [add_assoc,A.cocycle i j k x hx] }
  have hz : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap (fun x=>⟨Z.localTriv x,A.mem_U x⟩)
  let z₀ : Z.TotalSpace := ⟨b,ULift.up 0⟩
  let I : C(B,B) := ContinuousMap.id B
  obtain ⟨S,⟨_,hs⟩,_⟩ := hz.existsUnique_continuousMap_lifts I b z₀ rfl
  have hS (x : B) : (S x).1=x := congrFun hs x
  let q (i x : B) : C := ((Z.localTriv i) (S x)).2.down
  have Q (i x : B) : q i x=(S x).2.down+A.edge x i x := by
    change (S x).2.down+A.edge (S x).1 i (S x).1=_
    rw [hS x]
  refine ⟨q,?_,?_⟩
  · intro i x hx
    let e := Z.localTriv i
    have hsrc : S x∈e.source := by
      rw [e.source_eq]
      change (S x).1∈A.U i
      rwa [hS x]
    have hcont : ContinuousAt (fun y : B=>(e (S y)).2) x :=
      continuous_snd.continuousAt.comp
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc)).comp S.continuous.continuousAt)
    have hsing : {(e (S x)).2}∈𝓝 (e (S x)).2 :=
      (isOpen_discrete _).mem_nhds (by simp)
    filter_upwards [hcont.eventually hsing] with y he
    exact congrArg ULift.down (show (e (S y)).2=(e (S x)).2 from he)
  · intro i j x hx
    rw [Q j x,Q i x,add_assoc,A.cocycle x i j x ⟨⟨A.mem_U x,hx.1⟩,hx.2⟩]

#print axioms ActualDiscreteOverlapCharge.actual_global_trivialization
end
end EMClassification.Tod3.SpinObstruction