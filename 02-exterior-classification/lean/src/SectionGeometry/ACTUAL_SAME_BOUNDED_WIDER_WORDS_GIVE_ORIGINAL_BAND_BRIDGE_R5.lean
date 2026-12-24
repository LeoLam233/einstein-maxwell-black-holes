import TOD4_S1_ACTUAL_ORIGINAL_COMPACT_LACK_OF_ORBITS_BOUNDS_WIDER_UNIT_WORDS_R3
import TOD4_S1_ACTUAL_COMPACT_PHYSICAL_BOUNDED_ARCS_WITH_MOVING_ENDPOINTS_R2
import TOD4_S1_ACTUAL_BOUNDED_NATIVE_WORD_CLAMP_RETAINS_SAME_LOCAL_JETS
import TOD4_S1_ACTUAL_BOUNDED_WIDER_LIMIT_GIVES_SAME_FINITE_ORIGINAL_CAUSAL_ARC
import TOD4_S1_ACTUAL_SAME_MOVING_LIMIT_ENDPOINT_IN_ALL_PHYSICAL_BANDS_R2

open Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1800000 in
/-- The finite-duration part of the temporal-lemma compactness argument:
one sequence of actual widened future words gives one original causal
bridge in the exact limiting carrier, between the exact shrinking
closed physical end bands. -/
theorem ClassificationInput.actualS1_same_bounded_wider_words_produce_actual_original_causal_band_bridge
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K : Set M) (KC : IsCompact K) (KT : ∀ x∈K,H.g x (V x) (V x)<0)
    {I : Type*} [Fintype I] (p : I→M) (room : ∀ i,ActualS1OriginalFrozenClockRoom H V (p i))
    (χ : I→M→ℝ) (SC : ∀ i,ContMDiff STModel 𝓘(ℝ) ∞ (χ i)) (su : ∀ i,tsupport (χ i)⊆(room i).P)
    (cover : ∀ x∈K,∃ i,χ i x=1)
    (E : Topology.IsClosedEmbedding
      (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))∘Subtype.val : K→_))
    (R : ℝ) (R0 : 0≤R) (δ : ℕ→ℝ) (δp : ∀ n,0≤δ n) (δ0 : Tendsto δ atTop (𝓝 0))
    (W : ∀ n,ActualS1WidenedFiniteUnitWord H V (δ n) K) (bound : ∀ n,(W n).t (W n).n≤R)
    (E₀ E₁ : Set M) (E₀c : IsClosed E₀) (E₁c : IsClosed E₁) (Edis : Disjoint E₀ E₁)
    (outer : ∀ n,(W n).curve 0∈E₀ ∧ (W n).curve ((W n).t (W n).n)∈E₁)
    (U B₀ B₁ : ℕ→Set M) (UC : ∀ j,IsClosed (U j)) (BC₀ : ∀ j,IsClosed (B₀ j)) (BC₁ : ∀ j,IsClosed (B₁ j))
    (inside : ∀ j,∀ᶠ n in atTop,MapsTo (W n).curve (Icc (0:ℝ) ((W n).t (W n).n)) (U j))
    (ends : ∀ j,∀ᶠ n in atTop,(W n).curve 0∈B₀ j ∧ (W n).curve ((W n).t (W n).n)∈B₁ j) :
    ∃ (b : ℝ→M) (l : ℝ),ActualS1SameOriginalRoughCausalArc H (K∩⋂ j,U j) b l ∧
      b 0∈⋂ j,B₀ j ∧ b l∈⋂ j,B₁ j := by
  let F := Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))
  have FS (q : M) : ContDiffOn ℝ ∞ (F∘(extChartAt STModel q).symm) (extChartAt STModel q).target := by
    apply contDiffOn_pi.mpr
    intro i
    exact Tod4.actualS1_ordinary_native_coordinates_read_smooth_cutoff_observation
      (p i) q (χ i) (SC i) ((su i).trans (room i).Ps)
  obtain ⟨C,P⟩ := ActualS1WidenedFiniteUnitWord.same_physical_unit_word_observation_and_ae
    (H:=H) (V:=V) VS K KC KT F FS
  let d := fun n=>(W n).t (W n).n
  let a := fun n=>(W n).curve
  have d0 (n : ℕ) : 0≤d n := by
    change 0≤(W n).t (W n).n
    rw [←(W n).t0]
    exact (W n).mono (Nat.zero_le (W n).n)
  have DI (n : ℕ) : d n∈Icc (0:ℝ) R := ⟨d0 n,bound n⟩
  let aK := fun n (t : Icc (0:ℝ) (d n))=>(⟨a n t.val,(W n).inside t.property⟩ : K)
  have aL (n : ℕ) : LipschitzWith C ((F∘Subtype.val)∘aK n) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (P _ (W n)).1.dist_le_mul s.val s.property t.val t.property
  have An (j : ℕ) : ∀ᶠ n in atTop,∀ t,(aK n t).val∈U j :=
    (inside j).mono fun n X t=>X t.property
  have AO (n : ℕ) : (aK n ⟨0,le_rfl,(DI n).1⟩).val∈E₀ ∧
      (aK n ⟨d n,(DI n).1,le_rfl⟩).val∈E₁ := outer n
  obtain ⟨b,φ,l,Φ,bC,lR,l0,Dlim,_e0,_e1,bK,bL,conv⟩ :=
    Tod4.actualS1_bounded_original_compact_arcs_give_same_ambient_limit_with_both_end_events
      K KC F E E₀ E₁ E₀c E₁c Edis R R0 d DI aK C aL U UC An AO
  let a' := fun n s=>a (φ n) (Tod4.actualS1FiniteArcClockClamp (d (φ n)) (d0 (φ n)) s).val
  have ak (n : ℕ) (s : ℝ) : a' n s∈K :=
    (W (φ n)).inside (Tod4.actualS1FiniteArcClockClamp (d (φ n)) (d0 (φ n)) s).property
  have AL (n : ℕ) : LipschitzOnWith C (F∘a' n) (Icc (0:ℝ) R) := by
    let g := Tod4.actualS1FiniteArcClockClamp (d (φ n)) (d0 (φ n))
    have h := (aL (φ n)).comp (Tod4.actualS1_finite_arc_clock_clamp_lipschitz (d (φ n)) (d0 (φ n)))
    have Hh : (((F∘Subtype.val)∘aK (φ n))∘g)=F∘a' n := by funext; rfl
    change LipschitzWith (C*1) (((F∘Subtype.val)∘aK (φ n))∘g) at h
    rw [Hh,mul_one] at h
    exact h.lipschitzOnWith
  have JJ (n : ℕ) : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) (d n)→
      ActualS1WideUnitNativeJetAt H V (δ n) (a n) s := (P _ (W n)).2
  have J (j : ℝ) (jl : j<l) := H.actualS1_same_bounded_words_before_limiting_last_time_keep_native_jets
    V d d0 a δ δp JJ φ l j Dlim jl
  have c' (η : ℝ) (η0 : 0<η) :
      ∀ᶠ n in atTop,∀ s∈Icc (0:ℝ) R,dist (F (a' n s)) (F (b s))<η := conv η η0
  have limit (s : ℝ) (sR : s∈Icc (0:ℝ) R) :
      Tendsto (fun n=>F (a' n s)) atTop (𝓝 (F (b s))) := by
    apply Metric.tendsto_nhds.mpr
    intro η η0
    exact (c' η η0).mono fun n N=>N s sR
  have t0 : (0:ℝ)∈Icc (0:ℝ) R := ⟨le_rfl,R0⟩
  have start (n : ℕ) : a' n 0=a (φ n) 0 := by
    change a (φ n) (Tod4.actualS1FiniteArcClockClamp (d (φ n)) (d0 (φ n)) 0).val=_
    rw [Tod4.actualS1_finite_arc_clock_clamp_same_if_inside _ _ _ ⟨le_rfl,d0 (φ n)⟩]
  have finish (n : ℕ) : a' n (d (φ n))=a (φ n) (d (φ n)) := by
    change a (φ n) (Tod4.actualS1FiniteArcClockClamp (d (φ n)) (d0 (φ n)) (d (φ n))).val=_
    rw [Tod4.actualS1_finite_arc_clock_clamp_same_if_inside _ _ _ ⟨d0 (φ n),le_rfl⟩]
  refine ⟨b,l,?_,?_,?_⟩
  · exact H.actualS1_same_bounded_future_wider_observation_limit_is_original_rough_causal V p room χ SC su
      K (K∩⋂ j,U j) KC inter_subset_left a' b bC l R l0 lR.2
      (fun t T=>bK t (Icc_subset_Icc_right lR.2 T)) (fun x X=>cover x X.1) ak C (δ∘φ)
      (δ0.comp Φ.tendsto_atTop) bL (Eventually.of_forall AL) c' J
  · apply Tod4.actualS1_same_moving_clock_limit_keeps_all_closed_native_bands K KC F E R 0 t0
      (fun _=>0) (fun _=>t0) tendsto_const_nhds a' (⟨b 0,(bK 0 t0).1⟩ : K) C AL (limit 0 t0) B₀ BC₀
    intro j
    exact (Φ.tendsto_atTop.eventually (ends j)).mono fun n N=>⟨ak n 0,by rw [start]; exact N.1⟩
  · apply Tod4.actualS1_same_moving_clock_limit_keeps_all_closed_native_bands K KC F E R l lR
      (d∘φ) (fun n=>DI (φ n)) Dlim a' (⟨b l,(bK l lR).1⟩ : K) C AL (limit l lR) B₁ BC₁
    intro j
    exact (Φ.tendsto_atTop.eventually (ends j)).mono fun n N=>⟨ak n (d (φ n)),by
      change a' n (d (φ n))∈B₁ j
      rw [finish]
      exact N.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_bounded_wider_words_produce_actual_original_causal_band_bridge
