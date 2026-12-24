import TOD4_TOD5_S1_ACTUAL_EQUAL_TRUE_SHORT_CLASSES_FORCE_THE_ACTUAL_SMOOTH_TRANSVERSE_CHANGE_AT_EVERY_OVERLAP_POINT
import TOD4_TOD5_S1_ACTUAL_THE_LARGER_TRUE_TEMPORAL_PRODUCT_READS_THE_SAME_COMPACT_LABELLED_VERTICAL_ON_ITS_ENTIRE_SHORT_CLOCK
import TOD4_TOD5_S1_ACTUAL_THE_FINITE_LARGE_EXACT_RECTANGLES_PAY_ONE_UNIFORM_RECENTERED_SHORT_INTERVAL_AND_ITS_SAME_ROOT_ANCHOR_R2

namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3000000 in
/-- The entire short clock inside the larger native product
reads the same actual normalized ODE, even though some larger
product points may leave the cropped source. The real source
motion and all hypotheses used in transverse changes are thus
paid by the original larger exact charts and the short flow. -/
theorem ClassificationInput.actualS1_large_true_native_box_and_original_long_motion_pay_the_same_entire_short_clock_for_transverse_overlap
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (y : M)→TVec y) (B : Set X) (b : ℝ) (Φ : X×ℝ→X)
    (LC : ContinuousOn Φ (B×ˢIcc (-b) b)) (zero : ∀ x∈B,Φ (x,0)=x)
    (native : ∀ x∈B,∃ R : ActualS1PhysicalTemporalNativeRoom π τ V,
      ∀ t∈Ioo (-b) b,R.readsArc (fun s=>Φ (x,s)) t)
    (U : Set X) (UB : U⊆B) (r : ℝ) (rb : r≤b)
    (A : ActualS1ShortLocalFlowData U (fun p : ℝ×X=>Φ (p.2,p.1)) r)
    (D : Set X) (G : ActualS1LargeExactClockRectangle (Y:=SpaceModel) D τ)
    (N : ActualS1PhysicalTemporalNativeRoom π τ V)
    (reads : ∀ z∈G.F.source,N.readsArc (fun t=>G.F (t,z.2)) z.1)
    (a : ℝ) (buf : Icc (a-r) (a+r)⊆Ioo (G.a-2*G.d) (G.a+2*G.d)) :
    let T := actualS1ShortLocalFlowSetoid U (fun p : ℝ×X=>Φ (p.2,p.1)) r A
    let p : U→Quotient T := Quotient.mk T
    ∀ (e : OpenPartialHomeomorph (Quotient T) SpaceModel) (_WV : e.target⊆G.V)
      (base : ∀ y∈e.target,G.F (a,y)∈U)
      (_rep : ∀ y (Y : y∈e.target),e.symm y=p ⟨G.F (a,y),base y Y⟩),
      ∃ P : ActualS1LargerProductForShortTransverseChart U (fun p : ℝ×X=>Φ (p.2,p.1)) r A τ,
        P.e=e∧P.F=G.F∧P.a=a := by
  intro T p e WV base rep
  have full (y : SpaceModel) (Y : y∈e.target) (t : ℝ) (Tt : t∈Icc (a-r) (a+r)) :
      (t,y)∈G.F.source := G.src ⟨buf Tt,WV Y⟩
  refine ⟨⟨e,G.F,a,base,rep,G.clk,full,?_⟩,rfl,rfl,rfl⟩
  intro y Y t Tt
  let x := G.F (a,y)
  let c (s : ℝ) := G.F (a+s,y)
  have xB : x∈B := UB (base y Y)
  have sub : Icc (-r) r⊆Icc (-b) b := fun _ Q=>
    ⟨by linarith only [Q.1,rb],by linarith only [Q.2,rb]⟩
  have sub' : Ioo (-r) r⊆Ioo (-b) b := fun _ Q=>
    ⟨by linarith only [Q.1,rb],by linarith only [Q.2,rb]⟩
  have ar (s : ℝ) (Ss : s∈Ioo (-r) r) : a+s∈Icc (a-r) (a+r) :=
    ⟨by linarith only [Ss.1],by linarith only [Ss.2]⟩
  have cC : ContinuousOn c (Ioo (-r) r) :=
    G.F.continuousOn.comp ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
      (fun s Ss=>full y Y (a+s) (ar s Ss))
  have c0 : c 0=x := by simp only [c,add_zero,x]
  have cD (s : ℝ) (Ss : s∈Ioo (-r) r) : N.readsArc c s := by
    have N' := reads (a+s,y) (full y Y (a+s) (ar s Ss))
    refine ⟨N'.1,?_⟩
    have arD : HasDerivAt (fun s : ℝ=>a+s) 1 s := (hasDerivAt_id s).const_add a
    convert N'.2.scomp s arD using 1
    all_goals simp only [c,Function.comp_def,one_smul]
    all_goals rfl
  obtain ⟨R,RR⟩ := native x xB
  have same := H.actualS1_larger_genuine_original_product_uses_the_same_source_orbit_on_the_entire_short_clock
    π πC τ V B r A.positive Φ (LC.mono (prod_mono Subset.rfl sub)) x xB (zero x xB)
    c cC c0 R N (fun t Tt=>RR t (sub' Tt)) cD
  have sht : t-a∈Ioo (-r) r := ⟨by linarith only [Tt.1],by linarith only [Tt.2]⟩
  have out := same sht
  change Φ (G.F (a,y),t-a)=c (t-a) at out
  have eq : a+(t-a)=t := by ring
  simpa only [c,eq] using out

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_large_true_native_box_and_original_long_motion_pay_the_same_entire_short_clock_for_transverse_overlap
