import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Exact gluing of local primitives across the actual simply connected
exterior. The fibre is real constants with the discrete topology; the
covering and its section are built from the locally constant differences,
not assumed as extra spacetime data. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

structure LocalPrimitiveCover (B : Type*) [TopologicalSpace B] where
  U : B → Set B
  open_U : ∀ i, IsOpen (U i)
  mem_U : ∀ i, i ∈ U i
  p : B → B → ℝ
  transition : ∀ i j x, x ∈ U i ∩ U j →
    (fun y => p i y - p j y) =ᶠ[𝓝 x] fun _ => p i x - p j x

theorem LocalPrimitiveCover.global_germs
    {B : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
    (A : LocalPrimitiveCover B) (b : B) :
    ∃ f : B → ℝ, ∀ i x, x ∈ A.U i →
      ∃ c : ℝ, f =ᶠ[𝓝 x] fun y => A.p i y + c := by
  let D := ULift.{0} ℝ
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let τ (i j x : B) (c : D) : D := ULift.up (c.down + (A.p i x - A.p j x))
  have hc (i j : B) : ContinuousOn (fun z : B × D => τ i j z.1 z.2)
      ((A.U i ∩ A.U j) ×ˢ univ) := by
    intro z hz
    have hbase := (A.transition i j z.1 hz.1).comp_tendsto
      (continuous_fst.continuousAt : ContinuousAt (fun y : B × D => y.1) z)
    have hpt : {z.2} ∈ 𝓝 z.2 := (isOpen_discrete _).mem_nhds (by simp)
    have hd := (continuous_snd.continuousAt :
      ContinuousAt (fun y : B × D => y.2) z).eventually hpt
    have he : (fun y : B × D => τ i j y.1 y.2) =ᶠ[𝓝 z] fun _ => τ i j z.1 z.2 := by
      filter_upwards [hbase,hd] with y hy hh
      change A.p i y.1 - A.p j y.1 = A.p i z.1 - A.p j z.1 at hy
      change y.2 = z.2 at hh
      unfold τ
      rw [hy,hh]
    exact (show ContinuousAt (fun y : B × D => τ i j y.1 y.2) z from
      tendsto_const_nhds.congr' he.symm).continuousWithinAt
  let Z : FiberBundleCore B B D :=
    { baseSet := A.U
      isOpen_baseSet := A.open_U
      indexAt := id
      mem_baseSet_at := A.mem_U
      coordChange := τ
      coordChange_self := by intro i x _ c; cases c; simp [τ]
      continuousOn_coordChange := hc
      coordChange_comp := by
        intro i j k x _ c
        change ULift.up (c.down + (A.p i x - A.p j x) + (A.p j x - A.p k x)) =
          ULift.up (c.down + (A.p i x - A.p k x))
        congr 1
        ring }
  have hz : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap (fun x => ⟨Z.localTriv x, A.mem_U x⟩)
  let z0 : Z.TotalSpace := ⟨b, ULift.up 0⟩
  let I : C(B,B) := ContinuousMap.id B
  obtain ⟨S, ⟨_,hS⟩, _⟩ := hz.existsUnique_continuousMap_lifts I b z0 rfl
  have hs (y : B) : (S y).1 = y := congrFun hS y
  let f (y : B) := A.p (S y).1 (S y).1 + (S y).2.down
  refine ⟨f, ?_⟩
  intro i x hx
  let e := Z.localTriv i
  have he (y : B) :
      (e (S y)).2.down =
        (S y).2.down + (A.p (S y).1 (S y).1 - A.p i (S y).1) := rfl
  have hsrc : S x ∈ e.source := by
    rw [e.source_eq]
    change (S x).1 ∈ A.U i
    rwa [hs x]
  have hcont : ContinuousAt (fun y : B => (e (S y)).2) x :=
    continuous_snd.continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc)).comp S.continuous.continuousAt)
  have hsing : {(e (S x)).2} ∈ 𝓝 (e (S x)).2 := (isOpen_discrete _).mem_nhds (by simp)
  refine ⟨(e (S x)).2.down, ?_⟩
  filter_upwards [hcont.eventually hsing] with y hy
  change (e (S y)).2 = (e (S x)).2 at hy
  have hdown := congrArg ULift.down hy
  change f y = A.p i y + (e (S x)).2.down
  rw [← hdown, he y]
  unfold f
  rw [hs y]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.LocalPrimitiveCover.global_germs
