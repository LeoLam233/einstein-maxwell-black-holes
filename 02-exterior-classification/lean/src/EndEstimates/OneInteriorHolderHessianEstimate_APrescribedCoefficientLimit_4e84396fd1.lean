import TOD4_SCHAUDER_ACTUAL_SMALL_HEIGHT_TRUE_LINEAR_HOLDER_HESSIAN
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open Tod3.SpinClifford Tod3.SpinWeak
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "M₃" => Matrix Ix3 Ix3 ℝ

/-- The convergence assumption of the uniform affine interior estimate is
discharged for a whole, uniformly elliptic family on a genuine fixed ball:
a bad sequence of the nine centre entries would have a positive-definite
subsequential limit. Neither the limiting PDE nor a modulus in the family
parameter is assumed. -/
theorem c30rTod6_the_same_true_linear_holder_hessian_has_a_common_ball_and_price_for_all_coefficient_fields_with_the_original_elliptic_and_holder_reserves
    {T:Type*}(z:V)(R α ℓ B D:ℝ)(rp:0<R)(r1:R≤1)(ap:0<α)(a1:α<1)(lp:0<ℓ)(bp:0≤B)(dp:0≤D)
    (A:T→V→M₃)(dr:T→Ix3→V→ℝ)
    (aH:∀e i j,ActualGraphLocalScalarHolderBound (ball z R) α B (fun x=>A e x i j))
    (bH:∀e i,ActualGraphLocalScalarHolderBound (ball z R) α D (dr e i))
    (sym:∀e x,x∈ball z R→∀i j,A e x i j=A e x j i)
    (pos:∀e x,x∈ball z R→∀v:V,ℓ*‖v‖^2≤spinPhysicalQuadratic (A e x) (fun i=>v i)):
    ∃r>0,r≤R/8 ∧ ∃C≥0,∀e:T,∀(u f:V→ℝ)(b:ℝ),0<b→ContDiffOn ℝ 2 u (ball z (2*R)) →
      (∀x∈ball z R,|u x|≤b) → ActualGraphLocalScalarHolderBound (ball z R) α b f →
      EqOn (actualNewtonMatrixContraction (A e) (graphCoreHessian u))
        (actualGraphDriftCorrectedLoad f (dr e) u) (ball z R) →
      (∀i,ActualGraphLocalScalarHolderBound (ball z r) α (C*b) (graphDir (endUnitAxis i) u)) ∧
      (∀i j,ActualGraphLocalScalarHolderBound (ball z r) α (C*b) (fun x=>graphCoreHessian u x i j)):=by
  classical
  let Good(r C:ℝ)(e:T):Prop:=∀(u f:V→ℝ)(b:ℝ),0<b→ContDiffOn ℝ 2 u (ball z (2*R)) →
      (∀x∈ball z R,|u x|≤b) → ActualGraphLocalScalarHolderBound (ball z R) α b f →
      EqOn (actualNewtonMatrixContraction (A e) (graphCoreHessian u)) (actualGraphDriftCorrectedLoad f (dr e) u) (ball z R) →
      (∀i,ActualGraphLocalScalarHolderBound (ball z r) α (C*b) (graphDir (endUnitAxis i) u)) ∧
      (∀i j,ActualGraphLocalScalarHolderBound (ball z r) α (C*b) (fun x=>graphCoreHessian u x i j))
  change ∃r>0,r≤R/8 ∧ ∃C≥0,∀e,Good r C e
  by_contra no
  let rad(n:ℕ):ℝ:=min (R/8) (1/((n:ℝ)+1))
  have bad(n:ℕ):∃e,¬Good (rad n) n e:=by
    by_contra! yes
    apply no
    exact ⟨rad n,lt_min (by linarith) (by positivity),min_le_left _ _,(n:ℝ),Nat.cast_nonneg _,yes⟩
  choose e denied using bad
  let K:Set M₃:=univ.pi (fun _:Ix3=>univ.pi (fun _:Ix3=>Icc (-B) B))
  have kc:IsCompact K:=isCompact_univ_pi (fun _=>isCompact_univ_pi (fun _=>isCompact_Icc))
  have zm:z∈ball z R:=mem_ball_self rp
  have hits(n:ℕ):A (e n) z∈K:=fun i _ j _=>abs_le.mp ((aH (e n) i j).1 z zm)
  letI : FirstCountableTopology M₃ := inferInstanceAs (FirstCountableTopology (Ix3 → Ix3 → ℝ))
  obtain ⟨a₀,_,k,hk,lim⟩:=kc.isSeqCompact hits
  have L(i j:Ix3):Tendsto (fun n=>A (e (k n)) z i j) atTop (𝓝 (a₀ i j)):=by
    have rd:Continuous (fun a:M₃=>a i j):=by fun_prop
    exact rd.continuousAt.tendsto.comp lim
  have sy(i j:Ix3):a₀ i j=a₀ j i:=tendsto_nhds_unique (L i j) ((L j i).congr (fun n=>sym _ z zm j i))
  have pd(q:Tangent)(nq:q≠0):0<spinPhysicalQuadratic a₀ q:=by
    let v:V:=WithLp.toLp 2 q
    have nz:v≠0:=fun h=>nq (congrArg WithLp.ofLp h)
    have ct:Continuous (fun a:M₃=>spinPhysicalQuadratic a q):=by unfold spinPhysicalQuadratic;fun_prop
    have el:ℓ*‖v‖^2≤spinPhysicalQuadratic a₀ q:=ge_of_tendsto' (ct.continuousAt.tendsto.comp lim) (fun n=>pos (e (k n)) z zm v)
    exact (mul_pos lp (sq_pos_of_pos (norm_pos_iff.mpr nz))).trans_le el
  obtain ⟨r,rp',rR,C,C₀,price⟩:=actualGraph_same_small_height_convergent_drift_linear_Holder_Hessian z R α ℓ B D rp r1 ap a1 lp bp dp
    (fun n=>A (e (k n))) (fun n=>dr (e (k n))) a₀ sy pd (fun n=>aH _) (fun n=>bH _) (fun n=>sym _) (fun n=>pos _) L
  obtain ⟨t,ht⟩:=exists_nat_gt (max C (1/r))
  obtain ⟨n,hn,atn⟩:=((hk.tendsto_atTop.eventually (eventually_ge_atTop t)).and price).exists
  have realN:(t:ℝ)≤(k n:ℝ):=by exact_mod_cast hn
  have big:C≤(k n:ℝ):=(le_max_left _ _).trans (ht.le.trans realN)
  have below:rad (k n)≤r:=by
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity:(0:ℝ)<(k n:ℝ)+1)).2
    have ge:1/r≤(k n:ℝ)+1:=by linarith only [(le_max_right C (1/r)).trans (ht.le.trans realN)]
    exact ((div_le_iff₀ rp').1 ge).trans_eq (mul_comm _ _)
  apply denied (k n)
  intro u f b bpos uc ub fb eq
  obtain ⟨h₁,h₂⟩:=atn u f b bpos uc ub fb eq
  have small(g:V→ℝ)(paid:ActualGraphLocalScalarHolderBound (ball z r) α (C*b) g):
      ActualGraphLocalScalarHolderBound (ball z (rad (k n))) α ((k n:ℝ)*b) g:=
    actualGraph_Holder_local_mono_constant _ _ _ _ (mul_le_mul_of_nonneg_right big bpos.le) _ (actualGraph_local_Holder_mono_domain _ _ (ball_subset_ball below) _ _ _ paid)
  exact ⟨fun i=>small _ (h₁ i),fun i j=>small _ (h₂ i j)⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_true_linear_holder_hessian_has_a_common_ball_and_price_for_all_coefficient_fields_with_the_original_elliptic_and_holder_reserves
