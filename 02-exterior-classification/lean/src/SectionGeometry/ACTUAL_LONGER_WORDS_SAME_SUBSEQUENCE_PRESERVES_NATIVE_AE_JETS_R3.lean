import TOD4_S1_ACTUAL_COMPACT_NATIVE_OBSERVATIONS_RESTORE_ACTUAL_HALF_LINE_R4
import TOD4_S1_ACTUAL_WIDENED_FINITE_WORD_NATIVE_AE_JETS_AT_TRUE_SPLICE_R3

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ActualS1WideUnitNativeJetAt
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (ε : ℝ)
    (a : ℝ→M) (s : ℝ) : Prop :=
  ∀ q : M,a s∈(extChartAt STModel q).source→
    let w := (extChartAt STModel q)∘a
    let u := deriv w s
    DifferentiableAt ℝ w s ∧ H.originalAuxiliaryNullMetric V q (w s) u u=1 ∧
      let G := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g q) (w s)) (writtenTime V q (w s)) ε
      G u u<0 ∧ G u (writtenTime V q (w s))<0

theorem actualS1_same_wide_unit_native_jet_congr_on_time_germ
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (ε : ℝ)
    (a b : ℝ→M) (s : ℝ) (E : a=ᶠ[𝓝 s]b) (J : ActualS1WideUnitNativeJetAt H V ε a s) :
    ActualS1WideUnitNativeJetAt H V ε b s := by
  intro q Q w u
  have same : a s=b s := E.eq_of_nhds
  let a' := (extChartAt STModel q)∘a
  have ev : a'=ᶠ[𝓝 s]w := E.mono (fun t T=>congrArg (extChartAt STModel q) T)
  obtain ⟨D,A,F,G⟩ := J q (same.symm ▸ Q)
  have dw := D.hasDerivAt.congr_of_eventuallyEq ev.symm
  have d : deriv a' s=deriv w s := dw.deriv.symm
  have oo : a' s=w s := congrArg (extChartAt STModel q) same
  change H.originalAuxiliaryNullMetric V q (a' s) (deriv a' s) (deriv a' s)=1 at A
  change Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g q) (a' s)) (writtenTime V q (a' s)) ε
    (deriv a' s) (deriv a' s)<0 at F
  change Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g q) (a' s)) (writtenTime V q (a' s)) ε
    (deriv a' s) (writtenTime V q (a' s))<0 at G
  rw [d,oo] at A F G
  exact ⟨dw.differentiableAt,A,F,G⟩

set_option maxHeartbeats 1000000 in
/-- A single subsequence of the actual long physical words gives a
native-valued half-line and retains the genuine a.e. unit jets on
every fixed finite interval. The literal clamping is never used
inside such an interval once its index is sufficiently large. -/
theorem ClassificationInput.actualS1_all_native_limits_from_same_longer_compact_physical_words
    {Y : Type*} [MetricSpace Y]
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (K : Set M) (Kc : IsCompact K) (F : M→Y)
    (FE : Topology.IsClosedEmbedding (F∘Subtype.val : K→Y))
    (d : ℕ→ℝ) (D : ∀ n : ℕ,(n:ℝ)≤d n)
    (a : ℕ→ℝ→M) (aK : ∀ n s,s∈Icc (0:ℝ) (d n)→a n s∈K)
    (C : NNReal) (L : ∀ n,LipschitzOnWith C (F∘a n) (Icc (0:ℝ) (d n)))
    (U : ℕ→Set M) (Uc : ∀ j,IsClosed (U j))
    (inside : ∀ j,∀ᶠ n in atTop,∀ t∈Icc (0:ℝ) (d n),a n t∈U j)
    (δ : ℕ→ℝ) (δ0 : Tendsto δ atTop (𝓝 0)) (δp : ∀ n,0≤δ n)
    (J : ∀ n,∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) (d n)→
      ActualS1WideUnitNativeJetAt H V (δ n) (a n) s) :
    ∃ (b : ℝ→M) (a' : ℕ→ℝ→M) (δ' : ℕ→ℝ),Continuous b ∧
      (∀ t≥0,b t∈K∩⋂ j,U j) ∧ (∀ n s,a' n s∈K) ∧ Tendsto δ' atTop (𝓝 0) ∧
      LipschitzOnWith C (F∘b) (Ici (0:ℝ)) ∧
      (∀ n,LipschitzWith C (F∘a' n)) ∧
      (∀ j : ℕ,∀ e>0,∀ᶠ n in atTop,∀ s∈Icc (0:ℝ) (j:ℝ),dist (F (a' n s)) (F (b s))<e) ∧
      ∀ j : ℕ,∀ᶠ n in atTop,0≤δ' n ∧ ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) (j:ℝ)→
          ActualS1WideUnitNativeJetAt H V (δ' n) (a' n) s := by
  let b₀ := fun n (t : Icc (0:ℝ) (d n))=> (⟨a n t.val,aK n t.val t.property⟩ : K)
  have LL (n : ℕ) : LipschitzWith C ((F∘Subtype.val)∘b₀ n) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (L n).dist_le_mul s.val s.property t.val t.property
  obtain ⟨b,φ,φm,bC,bK,bL,tend⟩ := Tod4.actualS1_common_compact_observations_give_same_original_ambient_half_line
    K Kc F FE d D b₀ C LL U Uc
      (fun j=>(inside j).mono fun n N t=>N t.val t.property)
  let A := fun n (s : ℝ)=>a (φ n) (Tod4.actualS1FiniteArcClockClamp (d (φ n))
    (le_trans (Nat.cast_nonneg (φ n)) (D (φ n))) s).val
  have φT : Tendsto φ atTop atTop := φm.tendsto_atTop
  refine ⟨b,A,δ∘φ,bC,bK,fun n s=>aK _ _ (Subtype.property _),δ0.comp φT,bL,?_,tend,?_⟩
  · intro n
    have h := (LL (φ n)).comp (Tod4.actualS1_finite_arc_clock_clamp_lipschitz (d (φ n))
      (le_trans (Nat.cast_nonneg (φ n)) (D (φ n))))
    have E : (((F∘Subtype.val)∘b₀ (φ n))∘Tod4.actualS1FiniteArcClockClamp (d (φ n))
        (le_trans (Nat.cast_nonneg (φ n)) (D (φ n))))=F∘A n := by funext; rfl
    rw [E] at h
    simpa only [mul_one] using h
  · intro j
    have P : ∀ᶠ n in atTop,j+1≤φ n := φT.eventually (eventually_ge_atTop (j+1))
    filter_upwards [P] with n N
    refine ⟨δp (φ n),?_⟩
    have W : Ioo (0:ℝ) (j:ℝ)⊆Ioo 0 (d (φ n)) := by
      intro t T
      exact ⟨T.1,(T.2.trans_le (by exact_mod_cast (Nat.le_of_succ_le N))).trans_le (D (φ n))⟩
    filter_upwards [J (φ n)] with s Sj S
    apply actualS1_same_wide_unit_native_jet_congr_on_time_germ H V (δ (φ n)) (a (φ n)) (A n) s ?_ (Sj (W S))
    filter_upwards [isOpen_Ioo.mem_nhds (W S)] with t T
    change a (φ n) t=a (φ n) (Tod4.actualS1FiniteArcClockClamp (d (φ n))
      (le_trans (Nat.cast_nonneg (φ n)) (D (φ n))) t).val
    rw [Tod4.actualS1_finite_arc_clock_clamp_same_if_inside _ _ _ ⟨T.1.le,T.2.le⟩]

end
end EMClassification
#print axioms EMClassification.actualS1_same_wide_unit_native_jet_congr_on_time_germ
#print axioms EMClassification.ClassificationInput.actualS1_all_native_limits_from_same_longer_compact_physical_words

