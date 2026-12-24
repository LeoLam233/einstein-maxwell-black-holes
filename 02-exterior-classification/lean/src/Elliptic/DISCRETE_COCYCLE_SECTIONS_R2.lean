import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting

/-! A discrete atlas cocycle can be trivialised on the same simply
connected exterior, with a prescribed sheet at the original far base
point. This is the orientation-cover construction, independent of the
Maxwell field and of its zero set. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

structure DiscreteCocycle (B I F : Type*) [TopologicalSpace B] where
  U : I → Set B
  isOpenU : ∀ i, IsOpen (U i)
  idx : B → I
  memU : ∀ x, x ∈ U (idx x)
  transport : I → I → B → F → F
  self : ∀ i x, x ∈ U i → ∀ c, transport i i x c = c
  comp : ∀ i j k x, x ∈ U i ∩ U j ∩ U k →
    ∀ c, transport j k x (transport i j x c) = transport i k x c
  locally : ∀ i j x, x ∈ U i ∩ U j →
    (fun y => transport i j y) =ᶠ[𝓝 x] fun _ => transport i j x

theorem DiscreteCocycle.section
    {B I F : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
    [TopologicalSpace F] [DiscreteTopology F]
    (A : DiscreteCocycle B I F) (b : B) (c : F) :
    ∃ s : I → B → F,
      (∀ i, ContinuousOn (s i) (A.U i)) ∧
      (∀ i j x, x ∈ A.U i ∩ A.U j → A.transport i j x (s i x) = s j x) ∧
      s (A.idx b) b = c := by
  have hc (i j : I) : ContinuousOn (fun z : B × F => A.transport i j z.1 z.2)
      ((A.U i ∩ A.U j) ×ˢ univ) := by
    intro z hz
    have hbase := (A.locally i j z.1 hz.1).comp_tendsto
      (continuous_fst.continuousAt : ContinuousAt (fun y : B × F => y.1) z)
    have hp : {z.2} ∈ 𝓝 z.2 := (isOpen_discrete _).mem_nhds (by simp)
    have hf := (continuous_snd.continuousAt :
      ContinuousAt (fun y : B × F => y.2) z).eventually hp
    have he : (fun y : B × F => A.transport i j y.1 y.2) =ᶠ[𝓝 z]
        fun _ => A.transport i j z.1 z.2 := by
      filter_upwards [hbase,hf] with y h₁ h₂
      change A.transport i j y.1 = A.transport i j z.1 at h₁
      change y.2 = z.2 at h₂
      rw [h₁,h₂]
    exact (show ContinuousAt (fun y : B × F => A.transport i j y.1 y.2) z from
      tendsto_const_nhds.congr' he.symm).continuousWithinAt
  let Z : FiberBundleCore I B F :=
    { baseSet := A.U
      isOpen_baseSet := A.isOpenU
      indexAt := A.idx
      mem_baseSet_at := A.memU
      coordChange := A.transport
      coordChange_self := A.self
      continuousOn_coordChange := hc
      coordChange_comp := A.comp }
  have hz : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap (fun x => ⟨Z.localTriv (A.idx x), A.memU x⟩)
  let z0 : Z.TotalSpace := ⟨b, c⟩
  obtain ⟨S, ⟨h0,hS⟩, _⟩ := hz.existsUnique_continuousMap_lifts (ContinuousMap.id B) b z0 rfl
  have hs (x : B) : (S x).1 = x := congrFun hS x
  let s (i : I) (x : B) : F := (Z.localTriv i (S x)).2
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    have hmap : MapsTo S (A.U i) (Z.localTriv i).source := by
      intro x hx
      rw [(Z.localTriv i).source_eq]
      change (S x).1 ∈ A.U i
      rwa [hs x]
    exact continuous_snd.comp_continuousOn
      ((Z.localTriv i).continuousOn.comp S.continuous.continuousOn hmap)
  · intro i j x hx
    have hx0 := A.memU (S x).1
    have hi : (S x).1 ∈ A.U i := (hs x).symm ▸ hx.1
    have hj : (S x).1 ∈ A.U j := (hs x).symm ▸ hx.2
    change A.transport i j x (A.transport (A.idx (S x).1) i (S x).1 (S x).2) =
      A.transport (A.idx (S x).1) j (S x).1 (S x).2
    have h := A.comp (A.idx (S x).1) i j (S x).1 ⟨⟨hx0,hi⟩,hj⟩ (S x).2
    simpa only [hs x] using h
  · change (Z.localTriv (A.idx b) (S b)).2 = c
    rw [h0, Z.localTriv_apply]
    exact A.self (A.idx b) b (A.memU b) c

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.DiscreteCocycle.section
