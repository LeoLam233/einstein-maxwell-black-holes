import C30RTod5WeightedActualFixedExponent

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The interior point of an actual maximal graph uses three
unit tangent lines in its own normal coordinates. This is the
local differential price, not a bound on the graph's global angle. -/
structure C30RTod5RetainedWeightLinePrice {X : Type*} [TopologicalSpace X]
    (sig v : X→ℝ) (x : X) (a₀ C : ℝ) where
  q : Ix3→ℝ→X
  U : Set ℝ
  openU : IsOpen U
  zeroU : (0:ℝ)∈U
  a : ℝ
  low : a₀≤a
  line : ∀ i,q i 0=x∧ContinuousAt (q i) 0∧
    ContDiffOn ℝ 2 (sig∘q i) U∧ContDiffOn ℝ 2 ((Real.log∘v)∘q i) U
  positive : ∀ i t,t∈U→0<sig (q i t)
  grad : (∑ i : Ix3,(deriv (sig∘q i) 0)^2)=a^2*((v x)^2-1)
  lap : -(C*(v x)^2)≤(∑ i : Ix3,deriv (deriv (sig∘q i)) 0)
  logLap : (1/4)*(∑ i : Ix3,(deriv ((Real.log∘v)∘q i) 0)^2)-C*(v x)^2≤
    ∑ i : Ix3,deriv (deriv ((Real.log∘v)∘q i)) 0

set_option maxHeartbeats 0 in
/-- A whole fixed retained compact piece can have an artificial
boundary. At a positive-weight maximum it either inherits the
true boundary angle, or pays the exact same interior three-line
estimate. No control is needed on the part of the boundary where
the temporal barrier is nonpositive. The floor used in this proof
is only for taking a continuous maximum; the estimated constant
is independent of it and of the uncontrolled graph angle. -/
theorem c30rTod5_one_retained_compact_piece_keeps_the_weighted_angle_from_its_own_boundary_and_native_interior
    {X : Type*} [TopologicalSpace X] (K : Set X) (Kc : IsCompact K)
    (sig v : X→ℝ) (sigc : Continuous sig) (vc : ContinuousOn v K)
    (a₀ B C μ δ b : ℝ) (aP : 0<a₀) (CP : 0≤C) (μ₀ : 8≤μ) (δP : 0<δ) (bP : 1≤b)
    (chosen : C*(B^2+B)<(3/32)*μ*a₀^2)
    (sigP : ∀ x∈K,sig x≤B) (vP : ∀ x∈K,1≤v x)
    (boundary : ∀ x∈K\interior K,0<sig x→v x≤b)
    (price : ∀ x∈interior K,0<sig x→Nonempty (C30RTod5RetainedWeightLinePrice sig v x a₀ C)) :
    ∀ y∈K,δ≤sig y→v y≤Real.exp (Real.log (max 2 b)+μ*(Real.log B-Real.log δ)) := by
  intro y Y sy
  have μp : 0<μ := by linarith only [μ₀]
  have BP : 0<B := δP.trans_le (sy.trans (sigP y Y))
  have KN : K.Nonempty := ⟨y,Y⟩
  obtain ⟨z,Z,V⟩ := Kc.exists_isMaxOn KN vc
  let c := Real.log (v z)+1
  let ε := δ*Real.exp (-c/μ)
  have cP : 0<c := by
    dsimp only [c]
    linarith only [Real.log_nonneg (vP z Z)]
  have rP : 0<ε := mul_pos δP (Real.exp_pos _)
  have rd : ε<δ := by
    apply mul_lt_of_lt_one_right δP
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos cP) μp)
  have rlog : Real.log ε=Real.log δ-c/μ := by
    dsimp only [ε]
    rw [Real.log_mul δP.ne' (Real.exp_pos _).ne',Real.log_exp,neg_div,sub_eq_add_neg]
  let f (x : X) := Real.log (v x)+μ*Real.log (max (sig x) ε)
  have fC : ContinuousOn f K := (vc.log (fun x X=>(zero_lt_one.trans_le (vP x X)).ne')).add
    (continuousOn_const.mul ((sigc.max continuous_const).continuousOn.log
      (fun x _=>(rP.trans_le (le_max_right (sig x) ε)).ne')))
  obtain ⟨x,X,M⟩ := Kc.exists_isMaxOn KN fC
  have fy : μ*Real.log δ≤f y := by
    have G := Real.log_le_log δP (sy.trans (le_max_left (sig y) ε))
    exact (mul_le_mul_of_nonneg_left G μp.le).trans
      (le_add_of_nonneg_left (Real.log_nonneg (vP y Y)))
  have xε : ε<sig x := by
    by_contra A
    have A' : sig x≤ε := le_of_not_gt A
    have vmax : Real.log (v x)≤Real.log (v z) :=
      Real.log_le_log (zero_lt_one.trans_le (vP x X)) (V X)
    have e : μ*(c/μ)=c := by field_simp [μp.ne']
    have V₀ : μ*Real.log δ≤f x := fy.trans (M Y)
    dsimp only [f] at V₀
    rw [max_eq_right A',rlog,mul_sub,e] at V₀
    dsimp only [c] at V₀
    linarith only [V₀,vmax]
  have xp : 0<sig x := rP.trans xε
  have cap : v x≤max 2 b := by
    by_cases W : x∈interior K
    · obtain ⟨P⟩ := price x W xp
      have localMax (i : Ix3) :
          IsLocalMax (fun t=>((Real.log∘v)∘P.q i) t+μ*Real.log ((sig∘P.q i) t)) 0 := by
        have qi := P.line i
        have W₀ : P.q i 0∈interior K := by rw [qi.1]; exact W
        have nK := qi.2.1.tendsto.eventually (isOpen_interior.mem_nhds W₀)
        have P₀ : ε<sig (P.q i 0) := by rw [qi.1]; exact xε
        have con : ContinuousAt (sig∘P.q i) 0 :=
          sigc.continuousAt.comp qi.2.1
        have nS := con.tendsto.eventually (isOpen_Ioi.mem_nhds P₀)
        filter_upwards [nK,nS] with t k s
        have M₀ : f (P.q i t)≤f x := M (interior_subset k)
        change ε<sig (P.q i t) at s
        dsimp only [f] at M₀
        rw [max_eq_left s.le,max_eq_left xε.le] at M₀
        simpa only [Function.comp_apply,qi.1] using M₀
      have int : v x≤2 :=
        actualGraph_the_weighted_angle_cap_follows_from_the_same_three_original_line_jets_at_its_native_maximum
          (fun i=>(Real.log∘v)∘P.q i) (fun i=>sig∘P.q i) P.U P.openU P.zeroU
          (fun i=>(P.line i).2.2.2) (fun i=>(P.line i).2.2.1)
          (fun i t tU=>P.positive i t tU) μ (sig x) P.a a₀ B C (v x) μ₀ xp
          (sigP x X) aP P.low CP chosen (fun i=>by change sig (P.q i 0)=sig x; rw [(P.line i).1])
          localMax P.grad P.lap P.logLap
      exact int.trans (le_max_left _ _)
    · exact (boundary x ⟨X,W⟩ xp).trans (le_max_right _ _)
  have Clog : Real.log (v x)≤Real.log (max 2 b) :=
    Real.log_le_log (zero_lt_one.trans_le (vP x X)) cap
  have Slog : Real.log (sig x)≤Real.log B := Real.log_le_log xp (sigP x X)
  have e : Real.log (v y)+μ*Real.log δ≤Real.log (max 2 b)+μ*Real.log B := by
    have A : Real.log (v y)+μ*Real.log δ≤f y :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (Real.log_le_log δP (sy.trans (le_max_left (sig y) ε))) μp.le)
    have D := M Y
    have E : f x≤Real.log (max 2 b)+μ*Real.log B := by
      dsimp only [f]
      rw [max_eq_left xε.le]
      exact add_le_add Clog (mul_le_mul_of_nonneg_left Slog μp.le)
    exact A.trans (D.trans E)
  have e' : Real.log (v y)≤Real.log (max 2 b)+μ*(Real.log B-Real.log δ) := by
    rw [mul_sub]
    linarith only [e]
  have g := Real.exp_le_exp.mpr e'
  rwa [Real.exp_log (zero_lt_one.trans_le (vP y Y))] at g

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_retained_compact_piece_keeps_the_weighted_angle_from_its_own_boundary_and_native_interior
