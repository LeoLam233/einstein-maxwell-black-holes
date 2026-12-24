import TOD4_TOD5_S1_ACTUAL_A_TRUE_FUTURE_VERTICAL_CURVE_READS_ITS_SAME_CAUSAL_DIRECTION_IN_ANY_ORIGINAL_OLD_CUT_ROOM
import TOD4_TOD5_S1_ACTUAL_VISIBLE_WEAK_GRAPH_REUSES_ONE_RETAINED_ORIGINAL_PAIR_OF_SIDES_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2200000 in
/-- The nonlinear actual temporal product on the separated
thickening constructs its visible weak height from the same
original retained sides. Its physical projection is used only
on the real visible interval. At a true old-cut contact the
same physical future timelike derivative reads in the local
old-cut chart; no affine surrogate is needed. -/
theorem ClassificationInput.actualS1_true_nonlinear_temporal_window_constructs_its_visible_height_with_one_retained_original_cut
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (S₀ : ActualS1RetainedOriginalSides H a)
    (p : M) (γ : ℝ×Y→M)
    (lo hi : Y→ℝ) (LC : Continuous lo) (HC : Continuous hi) (order : ∀ y,lo y≤hi y)
    (actual : ∀ y,∀ t∈Ioo (lo y) (hi y),γ (t,y)∈H.outside)
    (C : ContinuousOn γ {q | q.1∈Ioo (lo q.2) (hi q.2)})
    (native : ∀ y,∀ t∈Ioo (lo y) (hi y),γ (t,y)∈(extChartAt STModel p).source ∧
      ∃ v,HasDerivAt (fun s=>extChartAt STModel p (γ (s,y))) v t ∧
        ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p) (extChartAt STModel p (γ (t,y))) v) :
    ∃ w : Y→ℝ, Continuous w ∧ ∀ y : Y,lo y≤w y∧w y≤hi y∧
      ∀ t∈Ioo (lo y) (hi y),∃ x : H.outside,x.val=γ (t,y) ∧
        (x∈H.cutComponent a↔w y=t) ∧ (t<w y→x∈S₀.past)∧(w y<t→x∈S₀.future) := by
  classical
  let U := {q : ℝ×Y | q.1∈Ioo (lo q.2) (hi q.2)}
  let f (q : ℝ×Y) := if A : γ q∈H.outside then (⟨γ q,A⟩ : H.outside) else a
  have read (q : ℝ×Y) (Q : q∈U) : (f q).val=γ q := by
    unfold f
    rw [dite_eq_left (actual q.2 q.1 Q)]
  have fC : ContinuousOn f U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have K : Continuous (fun q : U=>γ q.val) := continuousOn_iff_continuous_domRestrict.mp C
    exact (K.subtype_mk (fun q : U=>actual q.val.2 q.val.1 q.property)).congr
      (fun q=>Subtype.ext (read q.val q.property).symm)
  have vel (y : Y) (t : ℝ) (T : t∈Ioo (lo y) (hi y)) (_ : f (t,y)∈H.cutComponent a)
      (I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion))
      (X : (f (t,y)).val∈I.U) :
      ∃ v,HasDerivAt (fun s=>extChartAt STModel I.a (f (s,y)).val) v t ∧
        ChartCausal (coordTensor H.g I.a) (writtenTime H.timeDirection I.a)
          (extChartAt STModel I.a (f (t,y)).val) v := by
    have CP : ContinuousOn (fun s=>γ (s,y)) (Ioo (lo y) (hi y)) :=
      C.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ S=>S)
    have K : γ (t,y)∈(extChartAt STModel I.a).source := by
       rw [←read (t,y) (show (t,y)∈U from T)]
       exact I.dom X
    obtain ⟨P,v,D,V⟩ := native y t T
    obtain ⟨w,M,F⟩ := H.actualS1_true_future_vertical_reads_future_timelike_derivative_in_every_old_cut_native_room
      (fun s=>γ (s,y)) t ((CP t T).continuousAt (isOpen_Ioo.mem_nhds T)) p I.a P K v D V
    have N : (fun s=>extChartAt STModel I.a (f (s,y)).val)=ᶠ[𝓝 t] (extChartAt STModel I.a)∘(fun s=>γ (s,y)) :=
      (isOpen_Ioo.eventually_mem T).mono (fun s S=>congrArg (extChartAt STModel I.a) (read (s,y) (show (s,y)∈U from S)))
    refine ⟨w,M.congr_of_eventuallyEq N,?_⟩
    rw [read (t,y) (show (t,y)∈U from T)]
    exact ⟨F.1.le,F.2⟩
  obtain ⟨Wc,W⟩ := H.actualS1_visible_physical_weak_graph_reads_one_retained_original_pair_of_sides
    a S₀ lo hi LC HC order f fC vel
  let w := actualS1VisibleWeakHeight lo hi (U∩f ⁻¹' S₀.past)
  exact ⟨w,Wc,fun y=>⟨(W y).1,(W y).2.1,fun t T=>
    ⟨f (t,y),read (t,y) (show (t,y)∈U from T),(W y).2.2.1 t T,(W y).2.2.2.1 t T,(W y).2.2.2.2 t T⟩⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_nonlinear_temporal_window_constructs_its_visible_height_with_one_retained_original_cut
