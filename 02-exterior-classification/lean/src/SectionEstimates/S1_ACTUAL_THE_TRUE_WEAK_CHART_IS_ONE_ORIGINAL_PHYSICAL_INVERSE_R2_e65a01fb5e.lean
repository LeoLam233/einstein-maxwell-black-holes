import TOD4_TOD5_S1_ACTUAL_THE_NATIVE_WEAK_HEIGHT_GERM_REPRESENTS_THE_SAME_CLOSED_VISIBLE_QUOTIENT_CLASS_R3
import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_NATIVE_CATALOGUE_PAYS_CONTINUOUS_OLD_CLOCKS_AND_TRUE_PHYSICAL_INVERSE_ROOMS_ALONG_EACH_CONTACT_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2400000 in
/-- The true local closed-visible weak graph over an actual
transverse coordinate patch is one section of the unchanged short
quotient. Each of its closed contacts retains the true original
physical inverse of the native catalogue product, also at a
collapsed wedge. This is the chart-wise input of the second clock. -/
theorem actualS1_actual_native_weak_chart_is_one_true_quotient_section_and_keeps_the_real_physical_inverse_at_each_contact
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (τ : X→ℝ)
    (V : (y : M)→TVec y) (D : Set X) (x : X)
    (G : ActualS1TrueFirstCatalogueEntry H π τ V D x)
    (U : Set X) (φ : ℝ×X→X) (r a : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (W : Set SpaceModel) (C : Set W)
    (base : ∀ y : W,G.box.F (a,y.val)∈U)
    (s : C→ℝ) (sC : Continuous s) (S : ∀ y : C,s y-a∈Icc (-r) r)
    (contact : ∀ y : C,G.box.F (s y,y.val.val)∈U)
    (full : ∀ t∈Icc (a-r) (a+r),∀ y∈W,(t,y)∈G.box.F.source)
    (move : ∀ y : C,φ (s y-a,G.box.F (a,y.val.val))=G.box.F (s y,y.val.val)) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient R := Quotient.mk R
    let β (y : W) := p ⟨G.box.F (a,y.val),base y⟩
    ∀ (Vopen : Set (Quotient R)),
      IsOpenEmbedding β → (∀ y,y∈C↔β y∈closure Vopen) →
      ∃ γ : Quotient R→U,ContinuousOn γ (closure Vopen∩range β)∧
        (∀ y : C,(γ (β y.val)).val=G.box.F (s y,y.val.val))∧
        (∀ q∈closure Vopen∩range β,p (γ q)=q)∧
        ∀ q∈closure Vopen∩range β,∃ e : OpenPartialHomeomorph X M,
          (γ q).val∈e.source∧EqOn π e e.source := by
  intro R p β Vopen BE read
  let e (z : ℝ×W) : X := G.box.F (z.1,z.2.val)
  have wr : Continuous (fun z : ℝ×W=>(z.1,z.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have EC : ContinuousOn e {z | z.1∈Icc (a-r) (a+r)} :=
    G.box.F.continuousOn.comp wr.continuousOn (fun z Z=>full z.1 Z z.2.val z.2.property)
  obtain ⟨γ,GC,Hγ,Pγ⟩ := actualS1_the_native_weak_contact_is_a_continuous_section_on_the_same_local_closed_visible_short_base
    U φ r A e a C s sC S base contact EC move (closure Vopen) BE read
  have Wγ (y : C) : (γ (β y.val)).val=G.box.F (s y,y.val.val) := congrArg Subtype.val (Hγ y)
  refine ⟨γ,GC,Wγ,Pγ,?_⟩
  intro q Q
  obtain ⟨y,E⟩ := Q.2
  have Cy : y∈C := (read y).mpr (E.symm ▸ Q.1)
  let w : C := ⟨y,Cy⟩
  have Sq : s w∈Icc (a-r) (a+r) :=
    ⟨by linarith only [(S w).1],by linarith only [(S w).2]⟩
  have phys := actualS1_each_genuine_native_catalogue_contact_owns_a_true_inverse_for_the_original_projection
    H π τ V D x G (s w,y.val) (full (s w) Sq y.val y.property)
  rw [←E,Wγ w]
  exact phys

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_actual_native_weak_chart_is_one_true_quotient_section_and_keeps_the_real_physical_inverse_at_each_contact
