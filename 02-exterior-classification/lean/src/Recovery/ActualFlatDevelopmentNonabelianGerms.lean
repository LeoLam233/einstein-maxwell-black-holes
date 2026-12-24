import TOD4_GLOBAL_PRIMITIVE_GERMS_R3
import Mathlib.Algebra.Group.Action.Defs

/-! Nonabelian developing germs for the simply connected open section:
the input is a locally Euclidean atlas, the overlaps may rotate or reflect.
The discrete structure group is used only as the fibre of the germ cover.
No anchored global parallel spinor and no completeness are required here. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

universe u v w
structure ActualFlatDevelopingAtlas (B : Type u) [TopologicalSpace B]
    (G : Type v) [Group G] (Y : Type w) [MulAction G Y] where
  U : B → Set B
  open_U : ∀ i,IsOpen (U i)
  mem_U : ∀ i,i∈U i
  read : B → B → Y
  motion : B → B → B → G
  same : ∀ i x,x∈U i → motion i i x=1
  comp : ∀ i j k x,x∈U i → x∈U j → x∈U k → motion i j x*motion j k x=motion i k x
  overlap : ∀ i j x,x∈U i → x∈U j → read i x=motion i j x • read j x
  germ : ∀ i j x,x∈U i → x∈U j → (motion i j)=ᶠ[𝓝 x](fun _=>motion i j x)

theorem ActualFlatDevelopingAtlas.exists_one_actual_developing_map
    {B : Type u} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
    {G : Type v} [Group G] {Y : Type w} [MulAction G Y]
    (A : ActualFlatDevelopingAtlas B G Y) (b : B) :
    ∃ f : B → Y,∀ i x,x∈A.U i → ∃ g : G,f=ᶠ[𝓝 x](fun y=>g • A.read i y) := by
  let D := ULift.{0} G
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let τ (i j x : B) (c : D) : D := ULift.up (c.down*A.motion i j x)
  have hc (i j : B) : ContinuousOn (fun z : B×D=>τ i j z.1 z.2) ((A.U i∩A.U j)×ˢuniv) := by
    intro z hz
    have hm := (A.germ i j z.1 hz.1.1 hz.1.2).comp_tendsto
      (continuous_fst.continuousAt : ContinuousAt (fun q : B×D=>q.1) z)
    have hpt : {z.2}∈𝓝 z.2 := (isOpen_discrete _).mem_nhds (by simp)
    have h := (continuous_snd.continuousAt : ContinuousAt (fun q : B×D=>q.2) z).eventually hpt
    have he : (fun q : B×D=>τ i j q.1 q.2)=ᶠ[𝓝 z](fun _=>τ i j z.1 z.2) := by
      filter_upwards [hm,h] with q hm' h'
      change A.motion i j q.1=A.motion i j z.1 at hm'
      change q.2=z.2 at h'
      unfold τ
      rw [hm',h']
    exact (show ContinuousAt (fun q : B×D=>τ i j q.1 q.2) z from
      tendsto_const_nhds.congr' he.symm).continuousWithinAt
  let Z : FiberBundleCore B B D :=
    { baseSet := A.U
      isOpen_baseSet := A.open_U
      indexAt := id
      mem_baseSet_at := A.mem_U
      coordChange := τ
      coordChange_self := by
        intro i x hx c
        cases c
        simp [τ,A.same i x hx]
      continuousOn_coordChange := hc
      coordChange_comp := by
        intro i j k x h c
        change ULift.up (c.down*A.motion i j x*A.motion j k x)=ULift.up (c.down*A.motion i k x)
        rw [mul_assoc,A.comp i j k x h.1.1 h.1.2 h.2] }
  have cover : IsCoveringMap Z.proj := IsFiberBundle.isCoveringMap
    (fun x=>⟨Z.localTriv x,A.mem_U x⟩)
  let z₀ : Z.TotalSpace := ⟨b,ULift.up 1⟩
  let I : C(B,B) := ContinuousMap.id B
  obtain ⟨S,⟨_,hS⟩,_⟩ := cover.existsUnique_continuousMap_lifts I b z₀ rfl
  have hs (y : B) : (S y).1=y := congrFun hS y
  let f (y : B) := (S y).2.down • A.read (S y).1 (S y).1
  refine ⟨f,?_⟩
  intro i x hx
  let e := Z.localTriv i
  have he (y : B) : (e (S y)).2.down=(S y).2.down*A.motion (S y).1 i (S y).1 := rfl
  have inside : S x∈e.source := by
    rw [e.source_eq]
    change (S x).1∈A.U i
    rwa [hs]
  have cont : ContinuousAt (fun y : B=>(e (S y)).2) x := continuous_snd.continuousAt.comp
    ((e.continuousOn.continuousAt (e.open_source.mem_nhds inside)).comp S.continuous.continuousAt)
  have singleton : {(e (S x)).2}∈𝓝 (e (S x)).2 := (isOpen_discrete _).mem_nhds (by simp)
  refine ⟨(e (S x)).2.down,?_⟩
  filter_upwards [(A.open_U i).eventually_mem hx,cont.eventually singleton] with y hy h
  change (e (S y)).2=(e (S x)).2 at h
  have eq := congrArg ULift.down h
  change f y=(e (S x)).2.down • A.read i y
  rw [←eq,he,mul_smul]
  unfold f
  rw [hs,←A.overlap y i y (A.mem_U y) hy]

#print axioms ActualFlatDevelopingAtlas.exists_one_actual_developing_map
end
end EMClassification.Tod3.Recovery
