import C30RLead14CompactControl
import Mathlib.Topology.Sequences

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

/-- A moving-point limit also follows every strictly increasing selection
of indices, even when the test sequence is given only on that selection. -/
theorem c30rLead14_moving_limit_follows_a_later_subsequence
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) (x : X)
    (h : ∀ b : ℕ → X,Tendsto b atTop (𝓝 x) →
      Tendsto (fun n => f n (b n)) atTop (𝓝 (g x)))
    (i : ℕ → ℕ) (im : StrictMono i) (a : ℕ → X) (aL : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => f (i n) (a n)) atTop (𝓝 (g x)) := by
  classical
  let b (n : ℕ) : X := if q : ∃ j,i j=n then a (Nat.find q) else x
  have atI (n : ℕ) : b (i n)=a n := by
    have E : ∃ j,i j=i n := ⟨n,rfl⟩
    have k : Nat.find E=n := im.injective (Nat.find_spec E)
    simp only [b,dif_pos E,k]
  have bL : Tendsto b atTop (𝓝 x) := by
    apply Metric.tendsto_atTop.mpr
    intro δ d₀
    obtain ⟨N,H⟩ := Metric.tendsto_atTop.mp aL δ d₀
    refine ⟨i N,?_⟩
    intro n nN
    by_cases E : ∃ j,i j=n
    · obtain ⟨j,rfl⟩ := E
      rw [atI]
      exact H j (im.le_iff_le.mp nN)
    · rw [show b n=x by simp only [b,dif_neg E],dist_self]
      exact d₀
  exact ((h b bL).comp im.tendsto_atTop).congr'
    (Eventually.of_forall (fun n => congrArg (f (i n)) (atI n)))

/-- Uniform convergence on a true compact part follows from its moving
value convergence. No extra common modulus is hypothesized. -/
theorem c30rLead14_moving_values_are_uniform_on_their_actual_compact_subset
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (K : Set X) (Kc : IsCompact K) (f : ℕ → X → Y) (g : X → Y) (hC : ContinuousOn g K)
    (h : ∀ x∈K,∀ a : ℕ → X,Tendsto a atTop (𝓝 x) →
      Tendsto (fun n => f n (a n)) atTop (𝓝 (g x))) :
    ∀ δ>0,∀ᶠ n in atTop,∀ y∈K,dist (f n y) (g y)<δ := by
  intro δ d₀
  by_contra no
  have F : ∃ᶠ n in atTop, ∃ y∈K,δ≤dist (f n y) (g y) := by
    apply (not_eventually.mp no).mono
    intro n H
    push_neg at H
    exact H
  obtain ⟨i,im,freq⟩ := extraction_of_frequently_atTop F
  choose a aK bad using freq
  obtain ⟨x,xK,j,jm,A⟩ := Kc.tendsto_subseq aK
  have HL := c30rLead14_moving_limit_follows_a_later_subsequence f g x (h x xK)
    (i∘j) (im.comp jm) (a∘j) A
  have gL : Tendsto (fun n=>g (a (j n))) atTop (𝓝 (g x)) :=
    (hC x xK).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨A,Eventually.of_forall (fun n=>aK (j n))⟩)
  have LL := HL.dist gL
  have near : ∀ᶠ n in atTop,dist (f (i (j n)) (a (j n))) (g (a (j n))) < δ := by
    simpa only [Function.comp_apply,dist_self] using
      (LL.eventually (Iio_mem_nhds (show dist (g x) (g x) < δ by simpa only [dist_self] using d₀)))
  obtain ⟨n,N⟩ := near.exists
  exact (not_lt_of_ge (bad (j n))) N

/-- Actual C30R slope coordinates continuously reconstruct the full
Fréchet derivative in operator norm. -/
def c30rLead14ReadPhysicalSlope : SpaceModel →L[ℝ] (SpaceModel →L[ℝ] ℝ) :=
  ∑ i : Ix3, (PiLp.proj 2 (fun _ : Ix3 => ℝ) i).smulRight
    (PiLp.proj 2 (fun _ : Ix3 => ℝ) i)

theorem c30rLead14_same_full_graph_jet_recovers_true_operator_slope
    (u : SpaceModel → ℝ) (x : SpaceModel) :
    c30rLead14ReadPhysicalSlope (actualGraphFullJetDisplay u x).2.2 = fderiv ℝ u x := by
  apply ContinuousLinearMap.ext
  intro y
  unfold c30rLead14ReadPhysicalSlope
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,PiLp.proj_apply,
    smul_eq_mul,actualGraph_same_regraph_actual_slope_in_Appendix_axis]
  have E := congrArg (fderiv ℝ u x) (sum_smul_endUnitAxis y)
  simp only [map_sum,map_smul,smul_eq_mul] at E
  rw [←E]
  apply Finset.sum_congr rfl
  intro i _
  simp only [_root_.smul_apply,PiLp.proj_apply,smul_eq_mul]
  ring

theorem c30rLead14_same_moving_jet_controls_value_and_operator_derivative_on_compacts
    (U K : Set SpaceModel) (UO : IsOpen U) (Kc : IsCompact K) (KU : K ⊆ U)
    (u : ℕ → SpaceModel → ℝ) (w : SpaceModel → ℝ) (wC : ContDiffOn ℝ ∞ w U)
    (mov : ∀ x∈U,∀ a : ℕ → SpaceModel,Tendsto a atTop (𝓝 x) →
      Tendsto (fun n=>actualGraphFullJetDisplay (u n) (a n)) atTop
        (𝓝 (actualGraphFullJetDisplay w x))) :
    ∀ δ>0,∀ᶠ n in atTop,∀ y∈K,
      dist (u n y,fderiv ℝ (u n) y) (w y,fderiv ℝ w y)<δ := by
  have D : ContinuousOn (fderiv ℝ w) U := (wC.fderiv_of_isOpen UO (m:=∞) (by simp)).continuousOn
  have R : Continuous (fun J : ActualGraphFullJet => (J.2.1,c30rLead14ReadPhysicalSlope J.2.2)) :=
    (continuous_fst.comp continuous_snd).prodMk
      (c30rLead14ReadPhysicalSlope.continuous.comp (continuous_snd.comp continuous_snd))
  apply c30rLead14_moving_values_are_uniform_on_their_actual_compact_subset K Kc
    (fun n y => (u n y,fderiv ℝ (u n) y)) (fun y => (w y,fderiv ℝ w y))
    ((wC.continuousOn.prodMk D).mono KU)
  intro x X a A
  have res : Tendsto (fun n => ((actualGraphFullJetDisplay (u n) (a n)).2.1,
      c30rLead14ReadPhysicalSlope (actualGraphFullJetDisplay (u n) (a n)).2.2))
      atTop (𝓝 ((actualGraphFullJetDisplay w x).2.1,
        c30rLead14ReadPhysicalSlope (actualGraphFullJetDisplay w x).2.2)) :=
    R.continuousAt.tendsto.comp (mov x (KU X) a A)
  simp_rw [c30rLead14_same_full_graph_jet_recovers_true_operator_slope] at res
  exact res

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_same_moving_jet_controls_value_and_operator_derivative_on_compacts
