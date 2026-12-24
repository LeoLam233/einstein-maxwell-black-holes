import TOD2_CORNER_ORIGINAL_COMMON_PERIOD_AND_AFFINE_MULTIPLIER
import Mathlib.Topology.Separation.Regular

/-! C30R §4.7: local label rooms must protect one *whole* period of
the actual common label flow.  The complementary compact region is
enlarged inside the true-origin set before any physical charts are
used; artificial positive and negative origins need no ambient images. -/
namespace EMClassification.WedgeEdge
open Set Filter Topology
noncomputable section
set_option autoImplicit false
variable {X:Type*} [TopologicalSpace X]

theorem gnc_actual_one_full_period_room_around_a_compact_set_of_labels
    (V C:Set X) (compact:IsCompact V) (op:IsOpen C) (T:ℝ) (F:ℝ→X→X)
    (flow:Continuous (fun z:ℝ×X=>F z.1 z.2))
    (orbit:∀y∈V,∀t∈Icc 0 T,F t y∈C) :
    ∃N:Set X,IsOpen N∧V⊆N∧∀y∈N,∀t∈Icc 0 T,F t y∈C := by
  let Q: Set (ℝ×X):=(fun z:ℝ×X=>F z.1 z.2) ⁻¹' C
  have O:IsOpen Q:=op.preimage flow
  have incl:Icc 0 T ×ˢ V⊆Q:=fun z h=>orbit z.2 h.2 z.1 h.1
  obtain ⟨L,N,_,no,J,K,row⟩:=generalized_tube_lemma isCompact_Icc compact O incl
  exact ⟨N,no,K,fun y hy t ht=>row (show (t,y)∈L ×ˢ N from ⟨J ht,hy⟩)⟩

theorem gnc_actual_compatible_one_period_rooms_leave_only_compact_true_corners
    [T2Space X] [CompactSpace X]
    (Vp Vm Cp Cm U:Set X) (pK:IsCompact Vp) (mK:IsCompact Vm)
    (np:Disjoint Vp Vm) (pO:IsOpen Cp) (mO:IsOpen Cm) (uO:IsOpen U)
    (all:∀y:X,y∉U→y∈Vp∪Vm) (T:ℝ) (F:ℝ→X→X)
    (flow:Continuous (fun z:ℝ×X=>F z.1 z.2))
    (fp:∀y∈Vp,∀t∈Icc 0 T,F t y∈Cp) (fm:∀y∈Vm,∀t∈Icc 0 T,F t y∈Cm) :
    ∃P N A:Set X,IsOpen P∧IsOpen N∧IsOpen A∧Vp⊆P∧Vm⊆N∧
    Disjoint (closure P) (closure N)∧
    (∀y∈closure P,∀t∈Icc 0 T,F t y∈Cp)∧(∀y∈closure N,∀t∈Icc 0 T,F t y∈Cm)∧
    (P∪N)ᶜ⊆A∧closure A⊆U∧IsCompact (closure A)∧
    (∀y:X,y∈P∨y∈N∨y∈A) := by
  classical
  obtain ⟨Lp,pOp,hp,pTime⟩:=gnc_actual_one_full_period_room_around_a_compact_set_of_labels Vp Cp pK pO T F flow fp
  obtain ⟨Lm,mOp,hm,mTime⟩:=gnc_actual_one_full_period_room_around_a_compact_set_of_labels Vm Cm mK mO T F flow fm
  have Ps:Vp⊆Lp∩Vmᶜ:=fun _ hx=>⟨hp hx,fun hy=>Set.disjoint_left.mp np hx hy⟩
  obtain ⟨P,po,hVp,hP,_⟩:=exists_open_between_and_isCompact_closure pK (pOp.inter mK.isClosed.isOpen_compl) Ps
  have Ms:Vm⊆Lm∩(closure P)ᶜ:=fun _ hx=>⟨hm hx,fun hy=>(hP hy).2 hx⟩
  obtain ⟨N,no,hVm,hN,_⟩:=exists_open_between_and_isCompact_closure mK (mOp.inter isClosed_closure.isOpen_compl) Ms
  have rem:IsClosed (P∪N)ᶜ:=(po.union no).isClosed_compl
  have sub:(P∪N)ᶜ⊆U:=by
    intro y h
    by_contra q
    rcases all y q with a|b
    · exact h (Or.inl (hVp a))
    · exact h (Or.inr (hVm b))
  obtain ⟨A,ao,aV,aU,aK⟩:=exists_open_between_and_isCompact_closure rem.isCompact uO sub
  refine ⟨P,N,A,po,no,ao,hVp,hVm,Set.disjoint_left.mpr (fun _ h₁ h₂=>(hN h₂).2 h₁),
    fun _ h=>pTime _ (hP h).1,fun _ h=>mTime _ (hN h).1,aV,aU,aK,?_⟩
  intro y
  by_cases p:y∈P
  · exact Or.inl p
  by_cases n:y∈N
  · exact Or.inr (Or.inl n)
  · exact Or.inr (Or.inr (aV (show y∉P∪N from fun h=>h.elim p n)))
end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_one_full_period_room_around_a_compact_set_of_labels
#print axioms EMClassification.WedgeEdge.gnc_actual_compatible_one_period_rooms_leave_only_compact_true_corners
