import TOD4_TOD5_S1_ACTUAL_AFTER_SHRINKING_A_TRUE_CLOSED_WEAK_CHART_EVERY_CONTACT_IS_AN_ACTUAL_SHORT_SOURCE_MOTION
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_WEAK_CHART_IS_ONE_SECTION_OF_THE_ACTUAL_SHORT_QUOTIENT_AND_KEEPS_EVERY_ORIGINAL_PHYSICAL_INVERSE_R2
import TOD4_TOD5_S1_ACTUAL_AN_AMBIENT_TRUE_TEMPORAL_PRODUCT_RESTRICTS_TO_ONE_ACTUAL_OPEN_SHORT_QUOTIENT_SCREEN_R2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S X L : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 4400000 in
/-- The real weak height becomes a closed-visible section of the
unchanged short quotient on a smaller actual open screen. Its
positive contacts satisfy the canonical old label support, all
closed contacts retain their physical local inverse, and the old
centre itself remains precisely the given original point. -/
theorem actualS1_centered_true_native_weak_chart_keeps_the_literal_graph_height_strictly_inside_its_own_time_window
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (τ : X→ℝ)
    (V : (y : M)→TVec y) (D : Set X) (x : X)
    (G : ActualS1TrueFirstCatalogueEntry H π τ V D x)
    (U : Set X) (Uo : IsOpen U) (φ : ℝ×X→X) (r a : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (y₀ : SpaceModel) (buf : Icc (a-r) (a+r)⊆Ioo (G.box.a-2*G.box.d) (G.box.a+2*G.box.d))
    (B S : Set L) (f : B→X)
    (R : ActualS1ExactVisibleNativeRectangle
      ((fun q : SpaceModel×ℝ=>G.box.F (q.2,q.1)) ⁻¹' D)
      {q | (q.2,q.1)∈G.box.F.source∧q.2∈Ioo (a-r) (a+r)∧G.box.F (q.2,q.1)∈U} y₀ a)
    (move : ∀ y∈ball y₀ R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),
      φ (t-a,G.box.F (a,y))=G.box.F (t,y)) :
    let T := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient T := Quotient.mk T
    let Vopen := p '' (Subtype.val ⁻¹' D)
    let C : Set SpaceModel := {y | y∈ball y₀ R.r∧R.lo y≤R.hi y}
    ∀ (q₀ : C) (h : C→ℝ),
    q₀.val=y₀→h q₀=a→Continuous h→
    (∀ᶠ y in 𝓝 q₀,R.lo y.val<R.hi y.val→G.box.F (h y,y.val)∈f '' (Subtype.val ⁻¹' S)) →
    ∀ (W₁ W : Set SpaceModel) (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
      (base : ∀ y∈W₁,G.box.F (a,y)∈U),
      IsOpen W→y₀∈W→W⊆W₁→W₁⊆G.box.V→
      (∀ y (Y : y∈W₁),e.symm y=p ⟨G.box.F (a,y),base y Y⟩)→
      (∀ y∈W,(e.symm y∈Vopen↔R.lo y<R.hi y)∧(e.symm y∈closure Vopen↔R.lo y≤R.hi y))→
      IsOpenQuotientMap p→
      ∃ (Z : Set SpaceModel) (β : Z→Quotient T) (γ : Quotient T→U),
        IsOpen Z∧y₀∈Z∧Z⊆W∧Z⊆ball y₀ R.r∧IsOpenEmbedding β ∧
        (∀ y : Z,β y=e.symm y.val)∧
        ContinuousOn γ (closure Vopen∩range β)∧
        (∀ q∈closure Vopen∩range β,p (γ q)=q) ∧
        MapsTo (Subtype.val∘γ) (Vopen∩range β) (f '' (Subtype.val ⁻¹' S))∧
        (∀ q∈closure Vopen∩range β,∃ e : OpenPartialHomeomorph X M,(γ q).val∈e.source∧EqOn π e e.source)∧
        (∀ y : Z,∀ Y : y.val∈C,(γ (β y)).val=G.box.F (h ⟨y.val,Y⟩,y.val)) ∧
        (∀ y : Z,∀ Y : y.val∈C,h ⟨y.val,Y⟩∈Ioo (a-R.ρ) (a+R.ρ)) := by
  intro T p Vopen C q₀ h qp hq hC support W₁ W e base Wo YW WW WV eq exactV OP
  let F := G.box.F
  let J := Ioo (a-R.ρ) (a+R.ρ)
  have Ja : a∈J := ⟨by linarith only [R.ρ_pos],by linarith only [R.ρ_pos]⟩
  have xF (y : SpaceModel) (Y : y∈ball y₀ R.r) (t : ℝ) (T : t∈J) :
      (t,y)∈F.source∧t∈Ioo (a-r) (a+r)∧F (t,y)∈U :=
    R.buffer (show (y,t)∈ball y₀ R.r×ˢJ from ⟨Y,T⟩)
  obtain ⟨Z₀,Z₀o,YZ₀,Z₀W,working⟩ :=
    actualS1_true_closed_weak_height_contacts_become_literal_short_source_motions_after_a_single_open_shrinking
      F U φ a r y₀ _ R W Wo YW move q₀ h qp hq hC
  change {z : C | R.lo z.val<R.hi z.val→F (h z,z.val)∈f '' (Subtype.val ⁻¹' S)}∈𝓝 q₀ at support
  rw [nhds_subtype_eq_comap] at support
  obtain ⟨O,On,OH⟩ := mem_comap.mp support
  have On' : O∈𝓝 y₀ := by rwa [←qp]
  obtain ⟨O₁,OoP,O₁o,YO₁⟩ := _root_.mem_nhds_iff.mp On'
  let Z := Z₀∩O₁
  have Zo : IsOpen Z := Z₀o.inter O₁o
  have pZ : y₀∈Z := ⟨YZ₀,YO₁⟩
  have ZW : Z⊆W := fun _ Z=>(Z₀W Z.1).1
  have ZR : Z⊆ball y₀ R.r := fun _ Z=>(Z₀W Z.1).2
  have rect : J×ˢZ⊆F.source := fun q Q=>(xF q.2 (ZR Q.2) q.1 Q.1).1
  have guard : MapsTo F (J×ˢZ) U := fun q Q=>(xF q.2 (ZR Q.2) q.1 Q.1).2.2
  let baseZ (y : Z) : F (a,y.val)∈U := guard ⟨Ja,y.property⟩
  let β (y : Z) := p ⟨F (a,y.val),baseZ y⟩
  have βE : IsOpenEmbedding β :=
    (actualS1_a_real_ambient_clock_rectangle_inside_the_open_short_source_supplies_its_own_open_quotient_screen
      U Uo φ r A τ clk F G.box.clk a J isOpen_Ioo Ja Z Zo ⟨y₀,pZ⟩ rect guard
      (fun t T=>let Q:=(xF y₀ (mem_ball_self R.r_pos) t T).2.1
        ⟨by linarith only [Q.1],by linarith only [Q.2]⟩)
      (fun t T z Z=>move z (ZR Z) t T) OP).1
  have eβ (y : Z) : β y=e.symm y.val := (eq y.val (WW (ZW y.property))).symm
  let C₁ : Set Z := {z | R.lo z.val≤R.hi z.val}
  let j (z : C₁) : C := ⟨z.val.val, ZR z.val.property,z.property⟩
  let h₁ := h∘j
  have jC : Continuous j :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have h₁C : Continuous h₁ := hC.comp jC
  have read (y : Z) : y∈C₁↔β y∈closure Vopen := by
    rw [eβ]
    exact (exactV y.val (ZW y.property)).2.symm
  have full (t : ℝ) (TT : t∈Icc (a-r) (a+r)) (y : SpaceModel) (Y : y∈Z) :
      (t,y)∈F.source := G.box.src ⟨buf TT,WV (WW (ZW Y))⟩
  have work (y : C₁) := working (j y) y.val.property.1
  obtain ⟨γ,gC,gγ,pr,inv⟩ :=
    actualS1_actual_native_weak_chart_is_one_true_quotient_section_and_keeps_the_real_physical_inverse_at_each_contact
      H π τ V D x G U φ r a A Z C₁ baseZ h₁ h₁C
      (fun z=>Ioo_subset_Icc_self (work z).2.2.1)
      (fun z=>(work z).2.2.2.1) full (fun z=>(work z).2.2.2.2) Vopen βE read
  refine ⟨Z,β,γ,Zo,pZ,ZW,ZR,βE,eβ,gC,pr,?_,inv,?_,?_⟩
  · rintro q ⟨Q,⟨y,rfl⟩⟩
    have Y : R.lo y.val<R.hi y.val := (exactV y.val (ZW y.property)).1.mp (eβ y ▸ Q)
    let z : C₁ := ⟨y,Y.le⟩
    have h0 := OH (show (j z).val∈O from OoP y.property.2) Y
    change (γ (β y)).val∈f '' (Subtype.val ⁻¹' S)
    have eq : (γ (β y)).val=F (h (j z),y.val) := gγ z
    rw [eq]
    exact h0
  · intro y Y
    have C' : R.lo y.val≤R.hi y.val := Y.2
    let z : C₁ := ⟨y,C'⟩
    have compare : j z=(⟨y.val,Y⟩ : C) := Subtype.ext rfl
    simpa only [h₁,Function.comp_apply,compare] using gγ z
  · intro y Y
    let z : C₁ := ⟨y,Y.2⟩
    have compare : j z=(⟨y.val,Y⟩ : C) := Subtype.ext rfl
    simpa only [compare] using (work z).1

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_centered_true_native_weak_chart_keeps_the_literal_graph_height_strictly_inside_its_own_time_window
