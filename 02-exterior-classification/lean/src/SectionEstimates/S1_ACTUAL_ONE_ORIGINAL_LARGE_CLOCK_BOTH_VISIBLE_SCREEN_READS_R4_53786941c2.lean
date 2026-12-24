import TOD4_TOD5_S1_ACTUAL_THE_SAME_LONG_NATIVE_PRODUCT_CHOSES_ITS_OPEN_REAL_SHORT_QUOTIENT_CHART_AFTER_THE_SHORT_SOURCE_R3
import TOD4_TOD5_S1_ACTUAL_THE_REAL_LONG_ORIGINAL_ODE_AND_EXACT_RECEIVING_RECTANGLE_PAY_THE_SAME_SHORT_VISIBLE_SCREEN
import TOD4_TOD5_S1_ACTUAL_A_LOCAL_TRUE_QUOTIENT_SCREEN_READS_THE_SAME_CLOSED_VISIBLE_GAP_EVEN_WITH_LARGER_CAPS
import TOD4_TOD5_S1_ACTUAL_THE_FINITE_LARGE_EXACT_RECTANGLES_PAY_ONE_UNIFORM_RECENTERED_SHORT_INTERVAL_AND_ITS_SAME_ROOT_ANCHOR_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3500000 in
/-- The original same marked large clock rectangle pays both open and
closed visible projected regions in a genuine open chart of the small
quotient already chosen. This unifies ordinary, interior and natural
collapsed corners while preserving the true fixed-clock representatives. -/
theorem ClassificationInput.actualS1_same_large_native_product_keeps_genuine_short_source_rectangle_moves_and_both_exact_visible_screens
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (z : M)→TVec z)
    (B : Set X) (b : ℝ) (b₀ : 0<b) (Φ : X×ℝ→X) (LC : ContinuousOn Φ (B×ˢIcc (-b) b))
    (zero : ∀ x∈B,Φ (x,0)=x)
    (native : ∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom π τ V,
      ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t)
    (order : ∀ x∈B,∀ t∈Icc (-b) b,0<t→Chronological H.g H.timeDirection (π x) (π (Φ (x,t))))
    (U D : Set X) (Uo : IsOpen U) (UB : U⊆B) (r : ℝ) (rb : r≤b)
    (A : ActualS1ShortLocalFlowData U (fun p : ℝ×X=>Φ (p.2,p.1)) r)
    (clock : ∀ x∈U,∀ t∈Icc (-r) r,τ (Φ (x,t))=τ x+t)
    (F : ActualS1LargeExactClockRectangle (Y:=SpaceModel) D τ)
    (N : ActualS1PhysicalTemporalNativeRoom π τ V)
    (a : ℝ) (y₀ : SpaceModel) (Y₀ : y₀∈F.V) (X₀ : F.F (a,y₀)∈U∩closure D)
    (buf : Icc (a-r) (a+r)⊆Ioo (F.a-2*F.d) (F.a+2*F.d))
    (lS : ContDiffOn ℝ ∞ F.lo F.V) (hS : ContDiffOn ℝ ∞ F.hi F.V)
    (simple : ∀ y∈F.V,F.lo y=F.hi y→fderiv ℝ (F.hi-F.lo) y≠0)
    (ode : ∀ t∈Ioo (F.a-2*F.d) (F.a+2*F.d),∀ y∈F.V,N.readsArc (fun s=>F.F (s,y)) t) :
    let R := actualS1ShortLocalFlowSetoid U (fun p : ℝ×X=>Φ (p.2,p.1)) r A
    let p : U→Quotient R := Quotient.mk R
    let Vopen := p '' (Subtype.val ⁻¹' D)
    IsOpenQuotientMap p →
      ∃ (J : Set ℝ) (W₁ W₂ : Set SpaceModel),
        IsOpen J∧a∈J∧J⊆Ioo (a-r) (a+r)∧J⊆Ioo (F.a-2*F.d) (F.a+2*F.d)∧
        MapsTo F.F (J×ˢW₁) U∧
        IsOpen W₁∧IsOpen W₂∧y₀∈W₂∧W₂⊆W₁∧W₁⊆F.V∧
        ∃ (C : ∀ y∈W₁,F.F (a,y)∈U) (e : OpenPartialHomeomorph (Quotient R) SpaceModel),
          e.target=W₁ ∧ Topology.IsOpenEmbedding (fun w : W₁=>e.symm w.val) ∧
          (∀ t∈J,∀ y∈W₁,Φ (F.F (a,y),t-a)=F.F (t,y)) ∧
          (∀ y (Y : y∈W₁),e.symm y=p ⟨F.F (a,y),C y Y⟩) ∧
          ∀ y∈W₂,(e.symm y∈Vopen↔F.lo y<F.hi y)∧
            (e.symm y∈closure Vopen↔F.lo y≤F.hi y) := by
  intro R p Vopen OP
  let aL := F.a-2*F.d
  let aH := F.a+2*F.d
  have Qa : a∈Ioo aL aH := buf ⟨by linarith only [A.positive],by linarith only [A.positive]⟩
  obtain ⟨J,W,Jo,Wo,JL,WV,AJ,YW,guard,BE,e,_,eT,_,ev⟩ :=
    H.actualS1_original_long_product_constructs_its_own_open_native_short_quotient_chart_after_the_short_source_is_fixed
      π πC τ V B b b₀ Φ LC zero native order U Uo UB r rb A clock F.F N
      F.V F.Vo aL aH a y₀ Qa Y₀ X₀.1 F.src F.clk ode OP
  let C (y : W) : F.F (a,y.val)∈U := guard ⟨AJ,y.property⟩
  let β : W→Quotient R := fun y=>p ⟨F.F (a,y.val),C y⟩
  let y : W := ⟨y₀,YW⟩
  obtain ⟨O,Oo,OY,read⟩ :=
    H.actualS1_the_original_long_native_ode_makes_the_receiving_actual_exact_product_read_the_same_short_visible_screen
      π πC τ V B b b₀ Φ LC zero native order U D Uo UB r rb A F.F N
      a aL aH W Wo y (fun _ Z=>F.src ⟨Z.1,WV Z.2⟩) Qa buf X₀.2 C
      F.lo F.hi (F.lc.mono WV) (F.hc.mono WV)
      (fun t T w Z=>F.rectangle t T w (WV Z)) (fun t T w Z=>ode t T w (WV Z))
  let O' : Set SpaceModel := (Subtype.val : W→SpaceModel) '' O
  have O'o : IsOpen O' := Wo.isOpenMap_subtype_val _ Oo
  have OW : O'⊆W := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have OV : O'⊆F.V := OW.trans WV
  have pos (z : W) (Z : z.val∈O') : β z∈Vopen↔0<(F.hi-F.lo) z.val := by
    obtain ⟨q,Q,E⟩ := Z
    have same : q=z := Subtype.ext E
    have A := read z (same ▸ Q)
    exact A.trans sub_pos.symm
  have edge (z : SpaceModel) (Z : z∈O') (equality : (F.hi-F.lo) z=0) :
      DifferentiableAt ℝ (F.hi-F.lo) z ∧ fderiv ℝ (F.hi-F.lo) z≠0 :=
    ⟨((hS.sub lS).contDiffAt (F.Vo.mem_nhds (OV Z))).differentiableAt (by simp),
      simple z (OV Z) (sub_eq_zero.mp equality).symm⟩
  let J' := J∩Ioo (a-r) (a+r)
  have aj : a∈J' := ⟨AJ,by constructor <;> linarith only [A.positive]⟩
  have gJ : MapsTo F.F (J'×ˢW) U := fun _ Q=>guard ⟨Q.1.1,Q.2⟩
  have βread : (fun w : W=>e.symm w.val)=β := funext ev
  have eOpen : Topology.IsOpenEmbedding (fun w : W=>e.symm w.val) := βread.symm ▸ BE
  have move (t : ℝ) (T : t∈J') (z : SpaceModel) (Z : z∈W) :
      Φ (F.F (a,z),t-a)=F.F (t,z) := by
    have fC : ContinuousOn (fun w=>F.F (w,z)) (Ioo aL aH) :=
      F.F.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ S=>F.src ⟨S,WV Z⟩)
    have t₁ : t-a∈Ioo (-b) b :=
      ⟨by linarith only [T.2.1,rb],by linarith only [T.2.2,rb]⟩
    have Tr : a+(t-a)∈Ioo aL aH := by rw [show a+(t-a)=t by ring]; exact JL T.1
    have E := (H.actualS1_true_native_product_restarts_its_original_long_vertical_from_any_own_physical_clock
      π πC τ V B b b₀ Φ LC zero native order N (fun s=>F.F (s,z)) aL aH fC
      (fun s S=>ode s S z (WV Z)) a (t-a) Qa Tr t₁ (UB (guard ⟨AJ,Z⟩))).1
    rwa [show a+(t-a)=t by ring] at E
  refine ⟨J',W,O',Jo.inter isOpen_Ioo,aj,inter_subset_right,inter_subset_left.trans JL,gJ,
    Wo,O'o,⟨y,OY,rfl⟩,OW,WV,fun z Z=>C ⟨z,Z⟩,e,eT,eOpen,move,fun z Z=>ev ⟨z,Z⟩,?_⟩
  intro z Z
  let q : W := ⟨z,OW Z⟩
  have qE : e.symm z=β q := ev q
  rw [qE]
  refine ⟨(pos q Z).trans sub_pos,?_⟩
  have E := actualS1_local_positive_gap_in_a_true_quotient_chart_reads_the_closed_visible_base_without_any_redefined_quotient
    Vopen W O' O'o OW β BE (F.hi-F.lo) ((F.hc.sub F.lc).mono OV) edge pos q Z
  exact E.trans sub_nonneg

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_large_native_product_keeps_genuine_short_source_rectangle_moves_and_both_exact_visible_screens
