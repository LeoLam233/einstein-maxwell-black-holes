import TOD4_TOD5_S1_ACTUAL_ONE_COMMON_TRUE_CUTOFF_SINH_PAYS_EVERY_NATIVE_DONOR_ROOM_INCLUDING_ITS_OLD_ANNULAR_TRANSITION_R7
import TOD4_TOD5_S1_ACTUAL_THE_SAME_TRUE_CLOCKS_PAY_A_LIPSCHITZ_MOVED_HEIGHT_AND_A_SMOOTH_ORIGINAL_ANNULUS_DISPLACEMENT_R6
import TOD4_TOD5_S1_ACTUAL_THE_SAME_PRICED_RECEIVING_ROOM_AND_ACTUAL_MOVED_HEIGHT_PAY_A_GENUINE_SMOOTH_LOCAL_APPROXIMANT_R6

namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory WedgeEdge
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 18000000 in
/-- The common cutoff is first fixed on the raw transverse
base, including outside the transition annulus. The actual
overlap of each open sampling region with that annulus is
compact after taking its native closure. Use the old smooth
section only there. Genuine inward mollification then pays
an arbitrary value accuracy and a fixed strict margin on all
of the original compact visible targets. -/
theorem actualS1_one_genuine_cutoff_produces_arbitrarily_accurate_actual_cone_smoothers_for_the_finite_native_targets
    {I : Type*} [Fintype I]
    (Y V Vparent Inner Kt : I→Set SpaceModel)
    (Vo : ∀ i,IsOpen (V i)) (Io : ∀ i,IsOpen (Inner i)) (VC : ∀ i,IsCompact (closure (V i)))
    (VP : ∀ i,V i⊆Vparent i) (CVY : ∀ i,closure (V i)⊆Y i)
    (KtV : ∀ i,Kt i⊆closure (V i))
    (K : I→Set ActualS1NativeProductModel) (KC : ∀ i,IsCompact (K i)) (KV : ∀ i,Convex ℝ (K i))
    (u χ : I→SpaceModel→ℝ) (τ : I→ActualS1NativeProductModel→ℝ)
    (g : I→ActualS1NativeProductModel→ActualS1NativeProductMetric)
    (R : ∀ i,ActualS1NativePreSmoothingRoom (u i) (τ i) (g i) (Y i) (Vparent i) (K i))
    (χS : ∀ i q,q∈K i→ContDiffAt ℝ ∞ (χ i) q.2)
    (τS : ∀ i q,q∈K i→ContDiffAt ℝ ∞ (τ i) q)
    (valid : ∀ i x,x∈Y i→χ i x∈Icc (0:ℝ) 1)
    (one : ∀ i x,x∈Inner i→χ i x=1)
    (oldS : ∀ i x,x∈closure (V i)\Inner i→ContDiffAt ℝ ∞ (u i) x)
    (m : ℝ) (m₀ : 0<m)
    (old : ∀ i x,x∈closure (V i)\Inner i→∀ v : ActualS1NativeProductModel,
      g i (u i x,x) v v≤0→g i (u i x,x) v (1,0)<0→m*‖v‖≤v.1-fderiv ℝ (u i) x v.2)
    (d : I→SpaceModel) (e : I→ℝ) (ep : ∀ i,0<e i)
    (fit : ∀ i ε,ε∈Ioo (0:ℝ) (e i)→∀ x∈Kt i,∀ y : SpaceModel,‖y‖≤ε→x+ε•d i-y∈V i) :
    ∃ a>0,∃ ε₀>0,∀ ε∈Ioo (0:ℝ) ε₀,∃ μ>0,
      let w := fun i x=>u i x-ε*(χ i x*Real.sinh (a*τ i (u i x,x)))
      (∀ i x,x∈Y i→|w i x-u i x|≤(R i).tube/2∧(w i x,x)∈K i) ∧
      ∀ i b,b>0→∃ s : SpaceModel→ℝ,ContDiff ℝ ∞ s ∧
        ∀ x∈Kt i,|s x-w i x|<b∧(s x,x)∈K i∧
          ∀ v : ActualS1NativeProductModel,‖v‖=1→g i (s x,x) v v≤0→g i (s x,x) v (1,0)≤0→
            μ≤v.1-fderiv ℝ s x v.2 := by
  classical
  let Ann (i : I) := closure (V i)\Inner i
  have AC (i : I) : IsCompact (Ann i) := (VC i).inter_right (Io i).isClosed_compl
  have AY (i : I) : Ann i⊆Y i := fun _ X=>CVY i X.1
  have cover (i : I) : V i⊆Inner i∪Ann i := by
    intro x X
    by_cases H : x∈Inner i
    · exact Or.inl H
    · exact Or.inr ⟨subset_closure X,H⟩
  have paid (i : I) (a : ℝ) :=
    actualS1_one_true_compact_clock_and_native_cutoff_pay_the_moved_lipschitz_and_actual_smooth_annular_germs
      (u i) (χ i) (τ i) (g i) (Y i) (Vparent i) (Ann i) (K i) (R i)
      (KC i) (KV i) (χS i) (τS i) (AY i) (oldS i) a
  obtain ⟨a,a₀,ε₀,E₀,price⟩ :=
    actualS1_the_actual_finite_family_and_smooth_old_annulus_have_one_shared_cutoff_sinh_with_ae_donor_margin
      Y V Vparent Inner Ann Vo Io VP AC AY cover K u χ τ g R valid one
      (fun i x X=>(oldS i x X).differentiableAt (by simp))
      (fun i a=>(paid i a).2) m m₀ old
  refine ⟨a,a₀,ε₀,E₀,?_⟩
  intro ε E
  obtain ⟨c,c₀,U⟩ := price ε E
  refine ⟨c/4,by positivity,fun i x X=>(U i).1 x X,?_⟩
  intro i b b₀
  obtain ⟨B,L⟩ := (paid i a).1
  obtain ⟨C,_,lip⟩ := L ε
  exact actualS1_same_priced_native_room_produces_a_smooth_inward_approximation_of_its_actual_deformed_height
    (u i) _ (τ i) (g i) (Y i) (Vparent i) (K i) (R i)
    (V i) (Kt i) (Vo i) (VC i) (KtV i) (CVY i) (d i) (e i) (ep i)
    (fit i) C lip (fun x X=>((U i).1 x X).1) c c₀ (U i).2 b b₀

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_genuine_cutoff_produces_arbitrarily_accurate_actual_cone_smoothers_for_the_finite_native_targets
