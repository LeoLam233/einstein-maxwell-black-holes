import TOD4_S1_ACTUAL_TEMPORAL_NATIVE_RADIAL_DENSITY_SMOOTH
import Mathlib.Analysis.Calculus.BumpFunction.Basic

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A compact, true, simultaneous base/velocity room in the same
IVP as the Borel smoothing. The support test is needed only over
this compact base and the density is read back unchanged near q. -/
theorem actualS1_local_borel_smoother_with_original_compact_IVP_room
    (g : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O) (q : SpaceTimeModel) (qO : q∈O)
    (GS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
    (det : ∀ x∈O,(g x).det≠0) :
    ∃ (A : ActualChartIVP g O q) (U K : Set SpaceTimeModel) (δ : ℝ),
      IsOpen U ∧ q∈U ∧ IsCompact K ∧ U⊆K ∧ K⊆O ∧ 0<δ ∧
      (∀ x∈K,∀ v : SpaceTimeModel,‖v‖≤δ→(x,v)∈A.domain) ∧
      ∀ (ρ : GeodesicState→ℝ),ContDiffOn ℝ ∞ ρ (O×ˢuniv)→
         (∀ x∈K,∀ v : SpaceTimeModel,δ<‖v‖→ρ (x,v)=0)→
      ∀ (f : SpaceTimeModel→ℝ),Measurable f→∀ M : ℝ,
        (∀ y,0≤f y)→(∀ y,f y≤M)→
        ContDiffOn ℝ ∞ (fun x=>∫ v,ρ (x,v)*f (A.exp (x,v))) U := by
  obtain ⟨A,W,ε,Wo,qW,ε0,H⟩ :=
    actualS1_true_auxiliary_exp_produces_original_local_Borel_smoother g O Oo q qO GS det
  obtain ⟨s,s0,sWO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((Wo.inter Oo).mem_nhds (show q∈W∩O from ⟨qW,qO⟩))
  obtain ⟨d,d0,dA⟩ := Metric.mem_nhds_iff.mp (A.domain_open.mem_nhds A.domain_mem)
  let r := min s (d/2)
  have r0 : 0<r := lt_min s0 (half_pos d0)
  let K := closedBall q r
  let U := ball q (r/2)
  let δ := min ε (d/2)
  have δ0 : 0<δ := lt_min ε0 (half_pos d0)
  have KS : K⊆W∩O := (closedBall_subset_closedBall (min_le_left _ _)).trans sWO
  have UK : U⊆K := (ball_subset_ball (half_le_self r0.le)).trans ball_subset_closedBall
  refine ⟨A,U,K,δ,isOpen_ball,mem_ball_self (half_pos r0),isCompact_closedBall _ _,UK,
    KS.trans inter_subset_right,δ0,?_,?_⟩
  · intro x X v V
    apply dA
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
    exact ⟨((mem_closedBall.mp X).trans (min_le_right _ _)).trans_lt (half_lt_self d0),
      (V.trans (min_le_right _ _)).trans_lt (half_lt_self d0)⟩
  intro ρ R sup f F m F0 FM
  let b : ContDiffBump q := ⟨r/2,r,half_pos r0,half_lt_self r0⟩
  let φ : GeodesicState→ℝ := fun z=>b z.1*ρ z
  have off (x : SpaceTimeModel) (X : x∉K) : b x=0 :=
    b.zero_of_le_dist (le_of_lt (lt_of_not_ge (fun h=>X (mem_closedBall.mpr h))))
  have φS : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases Z : z.1∈O
    · exact (b.contDiff.contDiffAt.comp z contDiff_fst.contDiffAt).mul
        (R.contDiffAt ((Oo.prod isOpen_univ).mem_nhds ⟨Z,mem_univ _⟩))
    · have N : z.1∉K := fun k=>Z (KS k).2
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(continuous_fst : Continuous (Prod.fst : GeodesicState→SpaceTimeModel)).continuousAt.tendsto.eventually
        (isClosed_closedBall.isOpen_compl.eventually_mem N)] with y Y
      simp only [φ,off _ Y,zero_mul]
  have hs : ∀ x∈W,∀ v : SpaceTimeModel,ε<‖v‖→φ (x,v)=0 := by
    intro x _ v V
    by_cases X : x∈K
    · change b x*ρ (x,v)=0
      rw [sup x X v ((min_le_left _ _).trans_lt V),mul_zero]
    · change b x*ρ (x,v)=0
      rw [off x X,zero_mul]
  apply ((H φ φS hs f F m F0 FM).mono (UK.trans (KS.trans inter_subset_left))).congr
  intro x X
  have B : b x=1 := b.one_of_mem_closedBall (ball_subset_closedBall X)
  simp only [φ,B,one_mul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_local_borel_smoother_with_original_compact_IVP_room
