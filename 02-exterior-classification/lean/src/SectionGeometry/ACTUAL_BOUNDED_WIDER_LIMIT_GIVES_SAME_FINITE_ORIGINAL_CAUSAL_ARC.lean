import TOD4_S1_ACTUAL_SAME_BOUNDED_OBSERVATION_LIMIT_FROZEN_ROOM_GERM
import TOD4_S1_ACTUAL_RETURNING_NATIVE_CHART_AE_DERIVATIVE

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A genuine, nonconstant, locally Lipschitz future causal arc on
the indicated actual compact carrier. Each return germ is in the
old chart, with its real cone inequality and strict local clock. -/
def ActualS1SameOriginalRoughCausalArc
    (H : ClassificationInput (M:=M) (S:=S)) (K : Set M) (b : ℝ→M) (l : ℝ) : Prop :=
  0<l ∧ Continuous b ∧ MapsTo b (Icc (0:ℝ) l) K ∧
  ∀ t∈Ioo (0:ℝ) l,∃ (p : M) (r m : ℝ) (Q : NNReal) (ell : SpaceTimeModel→L[ℝ]ℝ),
    0<r ∧ 0<m ∧ ball t r⊆Ioo (0:ℝ) l ∧
    MapsTo b (ball t r) (extChartAt STModel p).source ∧
    LipschitzOnWith Q ((extChartAt STModel p)∘b) (ball t r) ∧
    (∀ᵐ s ∂(volume : Measure ℝ),s∈ball t r→
      let v := (extChartAt STModel p)∘b
      DifferentiableAt ℝ v s ∧ ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) (v s) (deriv v s)) ∧
    ∀ s∈ball t r,∀ q∈ball t r,s≤q→m*(q-s)≤ell (extChartAt STModel p (b q)-extChartAt STModel p (b s))

set_option maxHeartbeats 1450000 in
/-- The same bounded limit has a genuine original future causal
arc all the way between the two real endpoint events. Unlike the
old-cut special case, this argument does not require the carrier
to be achronal or the limiting arc to be null. -/
theorem ClassificationInput.actualS1_same_bounded_future_wider_observation_limit_is_original_rough_causal
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    {I : Type*} [Fintype I] (p : I→M)
    (room : ∀ i,ActualS1OriginalFrozenClockRoom H V (p i)) (χ : I→M→ℝ)
    (SC : ∀ i,ContMDiff STModel 𝓘(ℝ) ∞ (χ i))
    (su : ∀ i,tsupport (χ i)⊆(room i).P)
    (K K₀ : Set M) (Kc : IsCompact K) (KK : K₀⊆K)
    (a : ℕ→ℝ→M) (b : ℝ→M) (B : Continuous b)
    (l R : ℝ) (l0 : 0<l) (lr : l≤R)
    (bK : MapsTo b (Icc (0:ℝ) l) K₀)
    (full : ∀ x∈K₀,∃ i,χ i x=1) (aK : ∀ n s,a n s∈K)
    (C : NNReal) (δ : ℕ→ℝ) (δ0 : Tendsto δ atTop (𝓝 0))
    (L : LipschitzOnWith C (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))∘b) (Icc 0 R))
    (La : ∀ᶠ n in atTop,LipschitzOnWith C
      (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))∘a n) (Icc 0 R))
    (conv : ∀ d>0,∀ᶠ n in atTop,∀ s∈Icc (0:ℝ) R,
       dist (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i)) (a n s))
         (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i)) (b s))<d)
    (J : ∀ j<l,∀ᶠ n in atTop,0≤δ n ∧ ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) j →
      ∀ q : M,a n s∈(extChartAt STModel q).source→
        let w := (extChartAt STModel q)∘a n
        let u := deriv w s
        DifferentiableAt ℝ w s ∧ H.originalAuxiliaryNullMetric V q (w s) u u=1 ∧
          let G := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g q) (w s)) (writtenTime V q (w s)) (δ n)
          G u u<0 ∧ G u (writtenTime V q (w s))<0) :
    ActualS1SameOriginalRoughCausalArc H K₀ b l := by
  let U := fun i=>Ioo (0:ℝ) l∩(χ i∘b)⁻¹' Ioi (1/2:ℝ)
  let e : I→M→SpaceTimeModel := fun i y=>extChartAt STModel (p i) y
  have subR : Icc (0:ℝ) l⊆Icc (0:ℝ) R := Icc_subset_Icc_right lr
  have Uo (i : I) : IsOpen (U i) := isOpen_Ioo.inter (isOpen_Ioi.preimage ((SC i).continuous.comp B))
  have src (i : I) (s : ℝ) (X : s∈U i) : b s∈(extChartAt STModel (p i)).source :=
    (room i).Ps (su i (subset_tsupport _ (show b s∈support (χ i) from
      ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans X.2))))
  have control (i : I) (s : ℝ) (X : s∈U i) :
      let w := e i∘b
      let R := room i
      (DifferentiableAt ℝ w s→ChartCausal (coordTensor H.g (p i))
        (writtenTime H.timeDirection (p i)) (w s) (deriv w s)) ∧
      ∃ r>0,∀ u∈ball s r,∀ v∈ball s r,u≤v→(R.ε*(Real.sqrt R.b)⁻¹)*(v-u)≤R.ell (w v-w u) := by
    let j := (s+l)/2
    have sj : s<j := by dsimp only [j]; linarith only [X.1.2]
    have jl : j<l := by dsimp only [j]; linarith only [X.1.2]
    have Jl : Icc (0:ℝ) j⊆Icc (0:ℝ) l := Icc_subset_Icc_right jl.le
    have q := H.actualS1_same_bounded_physical_observation_limit_uses_frozen_room V p room χ SC su K Kc
      a b B j (fun z Z=>KK (bK (Jl Z))) aK C δ δ0 (L.mono (Jl.trans subR))
      (La.mono fun _ N=>N.mono (Jl.trans subR))
      (fun d d0=>(conv d d0).mono (fun _ N z Z=>N z (subR (Jl Z)))) (J j jl)
      i s X.1.1 sj X.2
    exact q
  refine ⟨l0,B,bK,fun t T=>?_⟩
  obtain ⟨i,I⟩ := full (b t) (bK ⟨T.1.le,T.2.le⟩)
  have tU : t∈U i := ⟨T,show (1/2:ℝ)<χ i (b t) by rw [I]; norm_num⟩
  have χS := Tod4.actualS1_original_smooth_cutoff_observation_has_genuine_physical_jets
    (p i) (χ i) (SC i) ((su i).trans (room i).Ps)
  have χC : Continuous (fun y=>χ i y • e i y) := continuous_snd.comp χS.continuous
  obtain ⟨A,AA⟩ := Kc.exists_bound_of_continuousOn χC.continuousOn
  obtain ⟨Q,QL⟩ := Tod4.actualS1_same_compact_observation_lipschitz_reads_original_chart
    χ e i b (U i) (1/2) (max A 0) (by norm_num) (le_max_right _ _)
    (fun _ X=>X.2.le)
    (fun s X=>(AA _ (KK (bK ⟨X.1.1.le,X.1.2.le⟩))).trans (le_max_left _ _))
    C (L.mono (fun s X=>subR (show s∈Icc (0:ℝ) l from ⟨X.1.1.le,X.1.2.le⟩)))
  obtain ⟨a₀,A0,P⟩ := (control i t tU).2
  obtain ⟨u,u0,Usub⟩ := Metric.isOpen_iff.mp (Uo i) t tU
  let r := min a₀ u
  have r0 : 0<r := lt_min A0 u0
  have rt : ball t r⊆U i := (ball_subset_ball (min_le_right _ _)).trans Usub
  have rk : ball t r⊆ball t a₀ := ball_subset_ball (min_le_left _ _)
  let m := (room i).ε*(Real.sqrt (room i).b)⁻¹
  have m0 : 0<m := mul_pos (room i).ε0 (inv_pos.mpr (Real.sqrt_pos.mpr (room i).b0))
  refine ⟨p i,r,m,Q,(room i).ell,r0,m0,fun s S=>(rt S).1,
    fun s S=>src i s (rt S),QL.mono rt,?_,fun s S z Z h=>P s (rk S) z (rk Z) h⟩
  filter_upwards [Tod4.actualS1_same_native_chart_return_times_ae_differentiable (e i∘b) (U i) (Uo i) Q QL]
    with s D S
  exact ⟨D (rt S),(control i s (rt S)).1 (D (rt S))⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_bounded_future_wider_observation_limit_is_original_rough_causal

