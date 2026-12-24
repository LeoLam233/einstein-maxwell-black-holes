import TOD4_TOD5_S1_ACTUAL_THE_RECENTERED_LARGE_EXACT_RECTANGLE_READS_THE_SAME_SHORT_VISIBLE_QUOTIENT_WITHOUT_PRESCRIBED_ROOT_RANGES_R2
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_PHYSICAL_PRODUCT_AT_ANY_NATIVE_CLOCK_RESTARTS_THE_SAME_ORIGINAL_LARGE_TUBE
import TOD4_TOD5_S1_ACTUAL_EVERY_RETAINED_ORIGINAL_LABEL_PAYS_ITS_OWN_COPIED_EXTERIOR_CLOSURE_AND_CLOSED_VISIBLE_TIME_FIBRE_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2750000 in
/-- Pay the short-quotient return in an honest larger receiving chart by
restarting the same original long labelled ODE at the receiving height.
The center's closed interval anchor is read from its original closure,
not separately assumed or selected. -/
theorem ClassificationInput.actualS1_the_original_long_native_ode_makes_the_receiving_actual_exact_product_read_the_same_short_visible_screen
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (z : M)→TVec z)
    (B : Set X) (b : ℝ) (b₀ : 0<b) (Φ : X×ℝ→X) (LC : ContinuousOn Φ (B×ˢIcc (-b) b))
    (zero : ∀ x∈B,Φ (x,0)=x)
    (native : ∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom π τ V,
      ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t)
    (order : ∀ x∈B,∀ t∈Icc (-b) b,0<t→Chronological H.g H.timeDirection (π x) (π (Φ (x,t))))
    (U D : Set X) (Uo : IsOpen U) (UB : U⊆B) (r : ℝ) (rb : r≤b)
    (A : ActualS1ShortLocalFlowData U (fun p : ℝ×X=>Φ (p.2,p.1)) r)
    (F : OpenPartialHomeomorph (ℝ×Y) X) (N : ActualS1PhysicalTemporalNativeRoom π τ V)
    (a l h : ℝ) (W : Set Y) (Wo : IsOpen W) (y₀ : W)
    (src : Ioo l h×ˢ W⊆F.source) (aJ : a∈Ioo l h)
    (buf : Icc (a-r) (a+r)⊆Ioo l h)
    (old : F (a,y₀.val)∈closure D)
    (C : ∀ y : W,F (a,y.val)∈U)
    (lo hi : Y→ℝ) (loC : ContinuousOn lo W) (hiC : ContinuousOn hi W)
    (read : ∀ t∈Ioo l h,∀ y∈W,F (t,y)∈D↔lo y<t∧t<hi y)
    (ode : ∀ t∈Ioo l h,∀ y∈W,N.readsArc (fun s=>F (s,y)) t) :
    let R := actualS1ShortLocalFlowSetoid U (fun p : ℝ×X=>Φ (p.2,p.1)) r A
    let p : U→Quotient R := Quotient.mk R
    let β (y : W) : Quotient R := p ⟨F (a,y.val),C y⟩
    ∃ O : Set W,IsOpen O∧y₀∈O∧
      ∀ y∈O,β y∈p '' (Subtype.val ⁻¹' D)↔lo y.val<hi y.val := by
  intro R p β
  let E (q : ℝ×W) : X := F (q.1,q.2.val)
  have original := actualS1_same_selected_exterior_closure_in_a_true_temporal_product_reads_its_closed_visible_interval
    F D _ W isOpen_Ioo Wo src lo hi loC hiC read a y₀.val aJ y₀.property old
  have base : ∀ᶠ q in 𝓝 (a,y₀),E q∈U := by
    let i (q : ℝ×W) : ℝ×Y := (q.1,q.2.val)
    have ic : Continuous i := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have F_at : ContinuousAt (F : ℝ×Y→X) (i (a,y₀)) :=
      F.continuousOn.continuousAt (F.open_source.mem_nhds (src ⟨aJ,y₀.property⟩))
    exact (F_at.comp ic.continuousAt).tendsto (Uo.mem_nhds (C y₀))
  have T (t : ℝ) (T : t∈Ioo (-r) r) : a+t∈Ioo l h :=
    buf ⟨by linarith only [T.1],by linarith only [T.2]⟩
  have M₀ (y : W) (t : ℝ) (Tt : t∈Ioo (-r) r) :
      Φ (E (a,y),t)=E (a+t,y) := by
    have cc : ContinuousOn (fun s=>F (s,y.val)) (Ioo l h) :=
      F.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ Z=>src ⟨Z,y.property⟩)
    have tB : t∈Ioo (-b) b := ⟨(neg_le_neg rb).trans_lt Tt.1,Tt.2.trans_le rb⟩
    exact (H.actualS1_true_native_product_restarts_its_original_long_vertical_from_any_own_physical_clock
      π πC τ V B b b₀ Φ LC zero native order N (fun s=>F (s,y.val)) l h cc
      (fun s S=>ode s S y.val y.property) a t aJ (T t Tt) tB (UB (C y))).1
  exact actualS1_any_large_exact_rectangle_recentred_at_an_old_label_reads_the_true_visible_short_quotient_without_measuring_both_roots_inside_the_short_source
    U D (fun p : ℝ×X=>Φ (p.2,p.1)) r A E a y₀ (lo∘Subtype.val) (hi∘Subtype.val)
    (continuousOn_iff_continuous_domRestrict.mp loC).continuousAt
    (continuousOn_iff_continuous_domRestrict.mp hiC).continuousAt
    original C base M₀ (fun y t Tt=>read (a+t) (T t Tt) y.val y.property)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_original_long_native_ode_makes_the_receiving_actual_exact_product_read_the_same_short_visible_screen
