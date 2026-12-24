import TOD4_WEIGHTED_ANGLE_R4
import TOD4_GRAPH_PHYSICAL_ANGLE_R2
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem physicalAngleTwiceDifferentiatedLineNotPositiveAtMaximum
    (f : ℝ→ℝ) (I : Set ℝ) (IO : IsOpen I) (i₀ : (0:ℝ)∈I)
    (fS : ContDiffOn ℝ 2 f I) (M : IsLocalMax f 0) :
    deriv (deriv f) 0≤0 := by
  by_contra! P
  have f₁ : ContDiffOn ℝ 1 (deriv f) I :=
    ((fS.fderiv_of_isOpen IO (m:=1) (by norm_num)).clm_apply (contDiffOn_const (c:=(1:ℝ))))
  have f₂ : ContDiffOn ℝ 0 (deriv (deriv f)) I :=
    ((f₁.fderiv_of_isOpen IO (m:=0) (by norm_num)).clm_apply (contDiffOn_const (c:=(1:ℝ))))
  obtain ⟨r,r₀,U⟩ := Metric.mem_nhds_iff.mp
    (show {t : ℝ|t∈I ∧ 0<deriv (deriv f) t ∧ f t≤f 0} ∈𝓝 0 from by
      filter_upwards [IO.eventually_mem i₀,
        (f₂.continuousOn.continuousAt (IO.mem_nhds i₀)).eventually (Ioi_mem_nhds P),M] with t T V L
      exact ⟨T,V,L⟩)
  have sc : StrictConvexOn ℝ (ball (0:ℝ) r) f :=
    strictConvexOn_of_deriv2_pos' (convex_ball _ _) (fS.continuousOn.mono (fun x X=>(U X).1))
      (fun x X=>(U X).2.1)
  have L : -(r/2)∈ball (0:ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg (half_pos r₀).le]
    exact half_lt_self r₀
  have R : r/2∈ball (0:ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (half_pos r₀).le]
    exact half_lt_self r₀
  have H := sc.lt_on_open_segment' L R (by linarith only [r₀] : -(r/2)≠r/2)
    (by norm_num : 0<(1:ℝ)/2) (by norm_num : 0<(1:ℝ)/2) (by norm_num : (1:ℝ)/2+1/2=1)
  rw [show ((1:ℝ)/2) • (-(r/2))+((1:ℝ)/2) • (r/2)=0 by
    simp only [smul_eq_mul]; ring] at H
  exact (not_lt_of_ge (max_le (U L).2.2 (U R).2.2)) H

set_option maxHeartbeats 10400000 in
private theorem physicalAngleWeightedLineReadsTheSameFirstAndSecondDerivatives
    (a b : ℝ→ℝ) (I : Set ℝ) (IO : IsOpen I) (i₀ : (0:ℝ)∈I)
    (aC : ContDiffOn ℝ 2 a I) (bC : ContDiffOn ℝ 2 b I)
    (P : ∀ t∈I,0<b t) (μ : ℝ) :
    let f := fun t=>a t+μ*Real.log (b t)
    (ContDiffOn ℝ 2 f I) ∧
      deriv f 0=deriv a 0+μ*(deriv b 0/b 0) ∧
      deriv (deriv f) 0=deriv (deriv a) 0+
        μ*((deriv (deriv b) 0*b 0-(deriv b 0)^2)/(b 0)^2) := by
  intro f
  have fs : ContDiffOn ℝ 2 f I :=
    aC.add (contDiffOn_const.mul (bC.log (fun t T=>(P t T).ne')))
  have ad (t : ℝ) (T : t∈I) : HasDerivAt a (deriv a t) t :=
    ((aC.contDiffAt (IO.mem_nhds T)).differentiableAt (by decide)).hasDerivAt
  have bd (t : ℝ) (T : t∈I) : HasDerivAt b (deriv b t) t :=
    ((bC.contDiffAt (IO.mem_nhds T)).differentiableAt (by decide)).hasDerivAt
  have f' (t : ℝ) (T : t∈I) : deriv f t=deriv a t+μ*(deriv b t/b t) := by
    have log := (Real.hasDerivAt_log (P t T).ne').comp t (bd t T)
    change HasDerivAt (fun y=>Real.log (b y)) ((b t)⁻¹*deriv b t) t at log
    have d := ((ad t T).add (log.const_mul μ)).deriv
    change deriv f t=deriv a t+μ*((b t)⁻¹*deriv b t) at d
    simpa only [div_eq_mul_inv,mul_comm ((b t)⁻¹) (deriv b t)] using d
  have a' : ContDiffOn ℝ 1 (deriv a) I :=
    ((aC.fderiv_of_isOpen IO (m:=1) (by norm_num)).clm_apply (contDiffOn_const (c:=(1:ℝ))))
  have b' : ContDiffOn ℝ 1 (deriv b) I :=
    ((bC.fderiv_of_isOpen IO (m:=1) (by norm_num)).clm_apply (contDiffOn_const (c:=(1:ℝ))))
  have E : deriv f=ᶠ[𝓝 0] fun t=>deriv a t+μ*(deriv b t/b t) :=
    (IO.eventually_mem i₀).mono (fun t T=>f' t T)
  have DA := ((a'.contDiffAt (IO.mem_nhds i₀)).differentiableAt (by decide)).hasDerivAt
  have DB := ((b'.contDiffAt (IO.mem_nhds i₀)).differentiableAt (by decide)).hasDerivAt
  have EE := (DA.add ((DB.div (bd 0 i₀) (P 0 i₀).ne').const_mul μ)).deriv
  refine ⟨fs,f' 0 i₀,?_⟩
  rw [E.deriv_eq]
  have Ee : (deriv a+fun y=>μ*(deriv b/b) y)=(fun t=>deriv a t+μ*(deriv b t/b t)) := by
    funext t
    simp only [Pi.add_apply,Pi.div_apply]
  rw [Ee] at EE
  simpa only [pow_two] using EE

set_option maxHeartbeats 10000000 in
/-- Use the actual three direction curves through a maximizer,
rather than supplying separate invented critical-point values.
Both the vanishing first differential and the nonpositive second
trace of the weighted logarithm are read on these same curves. -/
theorem actualGraph_the_weighted_angle_cap_follows_from_the_same_three_original_line_jets_at_its_native_maximum
    (η σ : Ix3→ℝ→ℝ) (I : Set ℝ) (IO : IsOpen I) (i₀ : (0:ℝ)∈I)
    (ηC : ∀ i,ContDiffOn ℝ 2 (η i) I) (σC : ∀ i,ContDiffOn ℝ 2 (σ i) I)
    (σP : ∀ i t,t∈I→0<σ i t)
    (μ τ a a₀ B C v : ℝ) (μ₀ : 8≤μ) (τ₀ : 0<τ) (τB : τ≤B)
    (α₀ : 0<a₀) (α₁ : a₀≤a) (C₀ : 0≤C)
    (chosen : C*(B^2+B)<(3/32)*μ*a₀^2)
    (origin : ∀ i,σ i 0=τ)
    (M : ∀ i,IsLocalMax (fun t=>η i t+μ*Real.log (σ i t)) 0)
    (gradient : (∑ i : Ix3,(deriv (σ i) 0)^2)=a^2*(v^2-1))
    (lapsig : -(C*v^2)≤∑ i : Ix3,deriv (deriv (σ i)) 0)
    (lapη : (1/4)*(∑ i : Ix3,(deriv (η i) 0)^2)-C*v^2≤
      ∑ i : Ix3,deriv (deriv (η i)) 0) :
    v≤2 := by
  let D (i : Ix3) := deriv (σ i) 0
  let E (i : Ix3) := deriv (η i) 0
  let L (i : Ix3) := deriv (deriv (σ i)) 0
  let K (i : Ix3) := deriv (deriv (η i)) 0
  let f (i : Ix3) := fun t=>η i t+μ*Real.log (σ i t)
  have X (i : Ix3) := physicalAngleWeightedLineReadsTheSameFirstAndSecondDerivatives
    (η i) (σ i) I IO i₀ (ηC i) (σC i) (σP i) μ
  have df (i : Ix3) : τ*E i= -(μ*D i) := by
    have U := (M i).deriv_eq_zero
    have eq := (X i).2.1
    rw [origin i,U] at eq
    change 0=E i+μ*(D i/τ) at eq
    field_simp [τ₀.ne'] at eq
    linarith only [eq]
  have hcrit : τ^2*(∑ i : Ix3,(E i)^2)=μ^2*(∑ i : Ix3,(D i)^2) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←mul_pow,df i,neg_sq, mul_pow]
  have one (i : Ix3) : τ^2*K i+μ*τ*L i-μ*(D i)^2≤0 := by
    have D2 := physicalAngleTwiceDifferentiatedLineNotPositiveAtMaximum
      (f i) I IO i₀ (X i).1 (M i)
    have row := (X i).2.2
    rw [origin i] at row
    change deriv (deriv (f i)) 0=K i+μ*((L i*τ-(D i)^2)/τ^2) at row
    rw [row] at D2
    have H := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg τ) D2
    have eq : τ^2*(K i+μ*((L i*τ-(D i)^2)/τ^2))=
         τ^2*K i+μ*τ*L i-μ*(D i)^2 := by
      field_simp [τ₀.ne']; ring
    rwa [eq] at H
  have hmax : τ^2*(∑ i : Ix3,K i)+μ*τ*(∑ i : Ix3,L i)-μ*(∑ i : Ix3,(D i)^2)≤0 := by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    exact Finset.sum_nonpos (fun i _=>one i)
  exact weighted_angle_no_large_interior μ a₀ B a v C μ₀ α₀ α₁ C₀ chosen
    (weighted_angle_scaled_cap μ τ B a v C _ _ _ _
      (by linarith only [μ₀]) τ₀ τB C₀ gradient hcrit lapsig lapη hmax)

set_option maxHeartbeats 8600000 in
/-- The compact filling has no artificially prescribed boundary
maximum. The shifted real temporal function is at least one on the
entire actual graph. The true three curves and their frame trace
are used at the maximizing point of the same graph. -/
theorem actualGraph_whole_compact_filling_has_one_uniform_angle_bound_from_its_real_buffered_temporal_prices
    {X : Type*} [TopologicalSpace X] [Nonempty X] [CompactSpace X]
    (sig v : X→ℝ) (sigc : Continuous sig) (vc : Continuous v)
    (a₀ B C : ℝ) (aP : 0<a₀) (BP : 0≤B) (CP : 0≤C)
    (sigP : ∀ x,1≤sig x∧sig x≤B) (vP : ∀ x,1≤v x)
    (price : ∀ x,∃ (q : Ix3→ℝ→X) (I : Set ℝ) (a : ℝ),IsOpen I∧(0:ℝ)∈I∧a₀≤a∧
      (∀ i,q i 0=x∧ContinuousAt (q i) 0∧
        ContDiffOn ℝ 2 (sig∘q i) I∧ContDiffOn ℝ 2 ((Real.log∘v)∘q i) I)∧
      (∑ i : Ix3,(deriv (sig∘q i) 0)^2)=a^2*((v x)^2-1)∧
      -(C*(v x)^2)≤(∑ i : Ix3,deriv (deriv (sig∘q i)) 0)∧
      (1/4)*(∑ i : Ix3,(deriv ((Real.log∘v)∘q i) 0)^2)-C*(v x)^2≤
        ∑ i : Ix3,deriv (deriv ((Real.log∘v)∘q i)) 0) :
    ∃ μ≥8,∀ x,v x≤Real.exp (Real.log 2+μ*Real.log B) := by
  obtain ⟨μ,μ₀,chosen⟩ := weighted_angle_mu_existence a₀ B C aP BP CP
  let f := fun x=>Real.log (v x)+μ*Real.log (sig x)
  have fC : Continuous f := (vc.log (fun x=>(zero_lt_one.trans_le (vP x)).ne')).add
    (continuous_const.mul (sigc.log (fun x=>(zero_lt_one.trans_le (sigP x).1).ne')))
  obtain ⟨x,_,M⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set X).Nonempty)
    fC.continuousOn
  obtain ⟨q,I,a,IO,i₀,aL,Q,grad,lap,logLap⟩ := price x
  have localMax (i : Ix3) :
      IsLocalMax (fun t=>((Real.log∘v)∘q i) t+μ*Real.log ((sig∘q i) t)) 0 := by
    apply Eventually.of_forall
    intro t
    change f (q i t)≤f (q i 0)
    rw [(Q i).1]
    exact M (mem_univ _)
  have cap : v x≤2 :=
    actualGraph_the_weighted_angle_cap_follows_from_the_same_three_original_line_jets_at_its_native_maximum
      (fun i=>(Real.log∘v)∘q i) (fun i=>sig∘q i) I IO i₀
      (fun i=>(Q i).2.2.2) (fun i=>(Q i).2.2.1)
      (fun i t _=>zero_lt_one.trans_le (sigP (q i t)).1) μ (sig x) a a₀ B C (v x)
      μ₀ (zero_lt_one.trans_le (sigP x).1) (sigP x).2 aP aL CP chosen
      (fun i=>by change sig (q i 0)=sig x; rw [(Q i).1]) localMax grad lap logLap
  refine ⟨μ,μ₀,?_⟩
  intro y
  have v₀ : 0<v y := zero_lt_one.trans_le (vP y)
  have zlog : 0≤Real.log (sig y) := Real.log_nonneg (sigP y).1
  have vL : Real.log (v x)≤Real.log 2 := Real.log_le_log (zero_lt_one.trans_le (vP x)) cap
  have bL : Real.log (sig x)≤Real.log B :=
    Real.log_le_log (zero_lt_one.trans_le (sigP x).1) (sigP x).2
  have F := M (mem_univ y)
  change Real.log (v y)+μ*Real.log (sig y)≤Real.log (v x)+μ*Real.log (sig x) at F
  have U : Real.log (v y)≤Real.log 2+μ*Real.log B :=
    (le_add_of_nonneg_right (mul_nonneg (by linarith only [μ₀]) zlog)).trans
      (F.trans (add_le_add vL (mul_le_mul_of_nonneg_left bL (by linarith only [μ₀]))))
  have J := Real.exp_le_exp.mpr U
  rwa [Real.exp_log v₀] at J

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_weighted_angle_cap_follows_from_the_same_three_original_line_jets_at_its_native_maximum
#print axioms EMClassification.Tod4.actualGraph_whole_compact_filling_has_one_uniform_angle_bound_from_its_real_buffered_temporal_prices
