import TOD4_S1_ACTUAL_ORIGINAL_FROZEN_CLOCK_ROOM_RECEIPT
import TOD4_S1_ACTUAL_WIDER_SEQUENCE_USES_SAME_PRESELECTED_PHYSICAL_CLOCK
import TOD4_S1_ACTUAL_SAME_FINITE_COMPACT_OBSERVATION_FULL_NATIVE_WINDOW
import TOD4_S1_ACTUAL_SMOOTH_CUTOFF_OBSERVATION_PHYSICAL_JETS_R4

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1400000 in
/-- Native germ of the same compact observation limit. Its two-point
clock and pointwise causal derivative use the exact preselected
physical chart of the positive observation slot. -/
theorem ClassificationInput.actualS1_same_physical_observation_limit_uses_frozen_room
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    {I : Type*} [Fintype I] (p : I→M)
    (room : ∀ i,ActualS1OriginalFrozenClockRoom H V (p i)) (χ : I→M→ℝ)
    (SC : ∀ i,ContMDiff STModel 𝓘(ℝ) ∞ (χ i))
    (su : ∀ i,tsupport (χ i)⊆(room i).P)
    (K : Set M) (Kc : IsCompact K)
    (a : ℕ→ℝ→M) (b : ℝ→M) (B : Continuous b)
    (inside : ∀ s≥0,b s∈K) (aK : ∀ n s,a n s∈K)
    (C : NNReal) (δ : ℕ→ℝ) (δ0 : Tendsto δ atTop (𝓝 0))
    (L : LipschitzOnWith C (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))∘b) (Ici 0))
    (La : ∀ j : ℕ,∀ᶠ n in atTop,LipschitzOnWith C
      (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))∘a n) (Icc 0 (j:ℝ)))
    (conv : ∀ j : ℕ,∀ d>0,∀ᶠ n in atTop,∀ s∈Icc (0:ℝ) (j:ℝ),
       dist (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i)) (a n s))
         (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i)) (b s))<d)
    (J : ∀ j : ℕ,∀ᶠ n in atTop,0≤δ n ∧ ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) (j:ℝ) →
      ∀ q : M,a n s∈(extChartAt STModel q).source→
        let w := (extChartAt STModel q)∘a n
        let u := deriv w s
        DifferentiableAt ℝ w s ∧ H.originalAuxiliaryNullMetric V q (w s) u u=1 ∧
          let G := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g q) (w s)) (writtenTime V q (w s)) (δ n)
          G u u<0 ∧ G u (writtenTime V q (w s))<0)
    (i : I) (t : ℝ) (T : 0<t) (P : 1/2<χ i (b t)) :
    let w := (extChartAt STModel (p i))∘b
    let R := room i
    (DifferentiableAt ℝ w t→ChartCausal (coordTensor H.g (p i)) (writtenTime H.timeDirection (p i)) (w t) (deriv w t)) ∧
    ∃ r>0,∀ s∈ball t r,∀ q∈ball t r,s≤q→
      (R.ε*(Real.sqrt R.b)⁻¹)*(q-s)≤R.ell (w q-w s) := by
  intro w R
  let e : I→M→SpaceTimeModel := fun j y=>extChartAt STModel (p j) y
  let U := fun j=>(room j).P
  have SU (j : I) (y : M) (Y : χ j y≠0) : y∈U j := su j (subset_tsupport _ Y)
  obtain ⟨j,Jj⟩ := exists_nat_gt t
  let O := Ioo (0:ℝ) (j:ℝ)∩(χ i∘b)⁻¹' Ioi (1/2:ℝ)
  have Oo : IsOpen O := isOpen_Ioo.inter (isOpen_Ioi.preimage ((SC i).continuous.comp B))
  have To : t∈O := ⟨⟨T,Jj⟩,P⟩
  obtain ⟨r,r0,rO⟩ := Metric.isOpen_iff.mp Oo t To
  let W := Ioo (t-r) (t+r)
  have WB : W=ball t r := by
    ext x
    change (t-r<x ∧ x<t+r) ↔ x∈ball t r
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> intro x <;> constructor <;> linarith only [x.1,x.2]
  have WO : W⊆O := by rw [WB]; exact rO
  have Wj : W⊆Ioo (0:ℝ) (j:ℝ) := WO.trans inter_subset_left
  have W0 : W⊆Ici (0:ℝ) := fun s S=>(Wj S).1.le
  have Wc : W⊆Icc (0:ℝ) (j:ℝ) := fun s S=>⟨(Wj S).1.le,(Wj S).2.le⟩
  have sm := Tod4.actualS1_original_smooth_cutoff_observation_has_genuine_physical_jets
    (p i) (χ i) (SC i) ((su i).trans R.Ps)
  have CS : Continuous (fun y=>χ i y • e i y) := continuous_snd.comp sm.continuous
  obtain ⟨A,AA⟩ := Kc.exists_bound_of_continuousOn CS.continuousOn
  have dbl (s : ℝ) (S : s∈W) : 2*(1/4:ℝ)≤χ i (b s) := by
    have P : (1/2:ℝ)<χ i (b s) := (WO S).2
    linarith only [P]
  obtain ⟨l,bb,la,uni⟩ := Tod4.actualS1_same_limit_compact_observation_controls_full_original_native_window
    χ e U i a b W (1/4) (max A 0) (by norm_num) (le_max_right _ _) dbl
    (fun s S=>(AA _ (inside s (W0 S))).trans (le_max_left _ _))
    (fun n s _=>(AA _ (aK n s)).trans (le_max_left _ _)) (SU i) C
    ((La j).mono fun _ X=>X.mono Wc) (L.mono W0)
    (fun d d0=>(conv j d d0).mono fun _ X s S=>X _ (Wc S))
  have JJ : ∀ᶠ n in atTop,0≤δ n ∧ ∀ᵐ s ∂(volume : Measure ℝ),s∈W→
      e i (a n s)∈R.K ∧ DifferentiableAt ℝ (e i∘a n) s ∧
      H.originalAuxiliaryNullMetric V (p i) (e i (a n s)) (deriv (e i∘a n) s) (deriv (e i∘a n) s)=1 ∧
      (let u := deriv (e i∘a n) s
       let G := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g (p i)) (e i (a n s)))
         (writtenTime V (p i) (e i (a n s))) (δ n)
       G u u≤0 ∧ G u (writtenTime V (p i) (e i (a n s)))≤0) := by
    filter_upwards [la,J j] with n N Q
    refine ⟨Q.1,?_⟩
    filter_upwards [Q.2] with s S X
    have Hs : a n s∈R.P := N.1 s X
    obtain ⟨D,Vv,A,F⟩ := S (Wj X) (p i) (R.Ps Hs)
    exact ⟨(R.inside Hs).1,D,Vv,A.le,F.le⟩
  have Uu := H.actualS1_same_widened_arcs_obey_preselected_original_clock V (p i) R.O R.Oo R.Ot
    R.K R.KO R.native R.widerObserver R.future (extChartAt STModel (p i) (p i)) R.ell R.ε R.b R.ε0 R.b0
    (fun x X u=>(R.quad x X u).2) (fun y Y=>R.clock y Y)
    (fun n=>e i∘a n) (e i∘b) (t-r) (t+r) δ δ0
    (fun s S=>R.inside (bb s S)) uni (la.mono fun _ N=>N.2) l JJ
  have tW : t∈W := by rw [WB]; exact mem_ball_self r0
  refine ⟨Uu.1 t tW,r,r0,?_⟩
  intro s S q Q sq
  have sW : s∈W := by rw [WB]; exact S
  have qW : q∈W := by rw [WB]; exact Q
  exact Uu.2 s sW q qW sq

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_physical_observation_limit_uses_frozen_room

