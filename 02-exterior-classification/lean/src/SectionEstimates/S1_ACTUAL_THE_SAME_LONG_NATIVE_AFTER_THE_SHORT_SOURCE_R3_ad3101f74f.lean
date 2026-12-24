import TOD4_TOD5_S1_ACTUAL_AN_AMBIENT_TRUE_TEMPORAL_PRODUCT_RESTRICTS_TO_ONE_ACTUAL_OPEN_SHORT_QUOTIENT_SCREEN_R2
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_PHYSICAL_PRODUCT_AT_ANY_NATIVE_CLOCK_RESTARTS_THE_SAME_ORIGINAL_LARGE_TUBE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3400000 in
/-- Start with the actual large physical product and the *already chosen*
small source. The genuine clock product itself then gives an open native
transverse chart of its actual short quotient, near the old label. No
commutation of the choices of the small source and the screen is needed. -/
theorem ClassificationInput.actualS1_original_long_product_constructs_its_own_open_native_short_quotient_chart_after_the_short_source_is_fixed
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (z : M)→TVec z)
    (B : Set X) (b : ℝ) (b₀ : 0<b) (Φ : X×ℝ→X) (LC : ContinuousOn Φ (B×ˢIcc (-b) b))
    (zero : ∀ x∈B,Φ (x,0)=x)
    (native : ∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom π τ V,
      ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t)
    (order : ∀ x∈B,∀ t∈Icc (-b) b,0<t→Chronological H.g H.timeDirection (π x) (π (Φ (x,t))))
    (U : Set X) (Uo : IsOpen U) (UB : U⊆B) (r : ℝ) (rb : r≤b)
    (A : ActualS1ShortLocalFlowData U (fun p : ℝ×X=>Φ (p.2,p.1)) r)
    (clock : ∀ x∈U,∀ t∈Icc (-r) r,τ (Φ (x,t))=τ x+t)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) X) (N : ActualS1PhysicalTemporalNativeRoom π τ V)
    (large : Set SpaceModel) (largeO : IsOpen large) (l h a : ℝ) (y₀ : SpaceModel)
    (aJ : a∈Ioo l h) (inside : y₀∈large) (aU : F (a,y₀)∈U)
    (src : Ioo l h×ˢlarge⊆F.source)
    (Fclock : ∀ q∈F.source,τ (F q)=q.1)
    (ode : ∀ t∈Ioo l h,∀ y∈large,N.readsArc (fun s=>F (s,y)) t) :
    let R := actualS1ShortLocalFlowSetoid U (fun p : ℝ×X=>Φ (p.2,p.1)) r A
    let p : U→Quotient R := Quotient.mk R
    IsOpenQuotientMap p →
    ∃ (J : Set ℝ) (W : Set SpaceModel),IsOpen J∧IsOpen W∧J⊆Ioo l h∧W⊆large∧
      ∃ (AJ : a∈J) (_YW : y₀∈W) (guarded : MapsTo F (J×ˢW) U),
        let β := fun y : W=>p ⟨F (a,y.val),guarded ⟨AJ,y.property⟩⟩
        Topology.IsOpenEmbedding β ∧
        ∃ e : OpenPartialHomeomorph (Quotient R) SpaceModel,
          e.source=range β ∧ e.target=W ∧ (∀ y : W,e (β y)=y.val) ∧
          ∀ y : W,e.symm y.val=β y := by
  intro R p O
  let D := (Ioo l h×ˢlarge) ∩ F ⁻¹' U
  have qD : (a,y₀)∈D := ⟨⟨aJ,inside⟩,aU⟩
  have Dopen : IsOpen D := by
    have H₀ : IsOpen (Ioo l h×ˢlarge) := isOpen_Ioo.prod largeO
    exact (F.continuousOn.mono src).isOpen_inter_preimage H₀ Uo
  obtain ⟨J₀,Jn,W₀,Wn,P⟩ := mem_nhds_prod_iff.mp (Dopen.mem_nhds qD)
  obtain ⟨J₁,Jin,Jo,Aj⟩ := mem_nhds_iff.mp Jn
  obtain ⟨W,Win,Wo,Y⟩ := mem_nhds_iff.mp Wn
  let J := J₁∩Ioo (a-r) (a+r)
  have Jo' : IsOpen J := Jo.inter isOpen_Ioo
  have Aj' : a∈J := ⟨Aj,by constructor <;> linarith only [A.positive]⟩
  have sub : J×ˢ W⊆D := fun _ Q=>P ⟨Jin Q.1.1,Win Q.2⟩
  have JL : J⊆Ioo l h := fun t T=>(sub (a:=(t,y₀)) ⟨T,Y⟩).1.1
  have WL : W⊆large := fun y Hy=>(sub (a:=(a,y)) ⟨Aj',Hy⟩).1.2
  have src' : J×ˢ W⊆F.source := fun _ S=>src (sub S).1
  have guard : MapsTo F (J×ˢ W) U := fun _ S=>(sub S).2
  have tS (t : ℝ) (T : t∈J) : t-a∈Ioo (-r) r :=
    ⟨by linarith only [T.2.1],by linarith only [T.2.2]⟩
  have M (t : ℝ) (T : t∈J) (y : SpaceModel) (Y : y∈W) :
      Φ (F (a,y),t-a)=F (t,y) := by
    have fC : ContinuousOn (fun s=>F (s,y)) (Ioo l h) :=
      F.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ S=>src ⟨S,WL Y⟩)
    have tB : t-a∈Ioo (-b) b :=
      ⟨(neg_le_neg rb).trans_lt (tS t T).1,(tS t T).2.trans_le rb⟩
    have T' : a+(t-a)∈Ioo l h := by rw [show a+(t-a)=t by ring]; exact JL T
    have eq := (H.actualS1_true_native_product_restarts_its_original_long_vertical_from_any_own_physical_clock
      π πC τ V B b b₀ Φ LC zero native order N (fun s=>F (s,y)) l h fC
      (fun s S=>ode s S y (WL Y)) a (t-a) aJ T' tB (UB (guard ⟨Aj',Y⟩))).1
    rwa [show a+(t-a)=t by ring] at eq
  obtain ⟨E,e,eS,eT,_,e₁,e₂⟩ :=
    actualS1_a_real_ambient_clock_rectangle_inside_the_open_short_source_supplies_its_own_open_quotient_screen
      U Uo (fun p : ℝ×X=>Φ (p.2,p.1)) r A τ clock F Fclock a J Jo' Aj' W Wo ⟨y₀,Y⟩ src' guard
      (fun t T=>Ioo_subset_Icc_self (tS t T)) M O
  exact ⟨J,W,Jo',Wo,JL,WL,Aj',Y,guard,E,e,eS,eT,e₁,e₂⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_long_product_constructs_its_own_open_native_short_quotient_chart_after_the_short_source_is_fixed
