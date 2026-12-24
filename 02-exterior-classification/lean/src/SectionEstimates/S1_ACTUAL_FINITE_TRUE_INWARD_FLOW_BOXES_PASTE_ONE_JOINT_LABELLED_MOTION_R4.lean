import TOD4_S1_ACTUAL_GROWING_LENGTH_WINDOWS_FROM_SAME_FINITE_ARCS_R3
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Compact

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A finite open slice cover packages the true local motions
into a single jointly continuous motion. Compatibility is on
actual labels in the source, not equality of projected endpoints.
Each box is evaluated on its own time subtype at the same
unrescaled common time. -/
theorem actualS1_finite_inward_labelled_flow_rooms_paste_after_one_common_time
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (J : Finset ι) (U : ι→Set X) (Uo : ∀ i∈J,IsOpen (U i))
    (cover : ∀ x : X,∃ i∈J,x∈U i)
    (r : ι→ℝ) (r0 : ∀ i∈J,0<r i)
    (b : (i : ι)→X×Icc (0:ℝ) (r i)→Y)
    (bc : ∀ i∈J,ContinuousOn (b i) (Prod.fst ⁻¹' U i))
    (eq : ∀ i∈J,∀ j∈J,∀ x∈U i∩U j,∀ t : ℝ,∀ h : t∈Icc (0:ℝ) (r i),∀ k : t∈Icc (0:ℝ) (r j),
      b i (x,⟨t,h⟩)=b j (x,⟨t,k⟩)) :
    ∃ (δ : ℝ) (_δ0 : 0<δ) (bound : ∀ i∈J,δ≤r i) (b' : X×Icc (0:ℝ) δ→Y),
      Continuous b' ∧
      ∀ i (I : i∈J) (x : X),x∈U i→∀ t : Icc (0:ℝ) δ,
        b' (x,t)=b i (x,⟨t.val,t.property.1,t.property.2.trans (bound i I)⟩) := by
  classical
  have existsbound (P : Finset ι) (PJ : P⊆J) : ∃ δ>0,∀ i∈P,δ≤r i := by
    induction P using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i P Ni IH =>
      have I : i∈J := PJ (Finset.mem_insert_self _ _)
      obtain ⟨δ,δ0,B⟩ := IH (fun j J'=>PJ (Finset.mem_insert_of_mem J'))
      refine ⟨min δ (r i),lt_min δ0 (r0 i I),fun j J'=>?_⟩
      rcases Finset.mem_insert.mp J' with rfl|J'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (B j J')
  obtain ⟨δ,δ0,B⟩ := existsbound J Subset.rfl
  let Q := X×Icc (0:ℝ) δ
  let a (i : ι) (I : i∈J) (t : Q) : X×Icc (0:ℝ) (r i) :=
    (t.1,⟨t.2.val,t.2.property.1,t.2.property.2.trans (B i I)⟩)
  have ac (i : ι) (I : i∈J) : Continuous (a i I) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  choose pick pickJ pickU using cover
  let m (t : Q) := b (pick t.1) (a (pick t.1) (pickJ t.1) t)
  have read (i : ι) (I : i∈J) (t : Q) (U' : t.1∈U i) :
      m t=b i (a i I t) :=
    eq (pick t.1) (pickJ t.1) i I t.1 ⟨pickU t.1,U'⟩ t.2.val _ _
  refine ⟨δ,δ0,B,m,?_,fun i I x X t=>read i I (x,t) X⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  let i := pick t.1
  have I : i∈J := pickJ t.1
  have T : t.1∈U i := pickU t.1
  have C : ContinuousOn (b i∘a i I) (Prod.fst ⁻¹' U i) :=
    (bc i I).comp (ac i I).continuousOn (fun _ U=>U)
  have openT : IsOpen (Prod.fst ⁻¹' U i : Set Q) := (Uo i I).preimage continuous_fst
  apply (C.continuousAt (openT.mem_nhds T)).congr_of_eventuallyEq
  filter_upwards [openT.eventually_mem T] with t' T'
  exact read i I t' T'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finite_inward_labelled_flow_rooms_paste_after_one_common_time
