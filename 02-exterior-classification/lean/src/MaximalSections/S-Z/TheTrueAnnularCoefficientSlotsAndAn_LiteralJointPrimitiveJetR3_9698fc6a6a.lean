import C30RTod5TheSameFinitePhysicalOpticalAnnularSlotsPayAllJointPressureJetsBeforeTheGraphSlopeIsInsertedR2
import C30RTod5TheSameWeightedOpticalFieldsSupplyAllFourPhysicalAnnularSlotJetsBeforeAnyHeightAmplitudeIsChosenR2
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PARAMETER_FINITE_SLOT_ITERATED_JETS_R2

namespace EMClassification.Tod4
open Set Function Metric ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

local notation "V" => SpaceModel
local notation "U" => (C30RTod5OpticalAnnularSlots→ℝ)

/-- All coefficients are read in the same four primitive slots.
Only the angle-theta slot is multiplied by its literal amplitude ratio. -/
def c30rTod5WireJointPrimitive (k:ℝ):U×(ℝ×V)→L[ℝ]C30RTod5ActualAnnularPrimitive :=
  let P : U×(ℝ×V)→L[ℝ]U:=ContinuousLinearMap.fst ℝ _ _
  let R : U×(ℝ×V)→L[ℝ](ℝ×V):=ContinuousLinearMap.snd ℝ _ _
  let γ:=ContinuousLinearMap.pi (fun i:Ix3=>ContinuousLinearMap.pi (fun j:Ix3=>
    (ContinuousLinearMap.proj (.inl (i,j))).comp P))
  let q:U×(ℝ×V)→L[ℝ]ℝ:=(ContinuousLinearMap.proj (.inr (.inl 0))).comp P
  let s:U×(ℝ×V)→L[ℝ]ℝ:=(ContinuousLinearMap.proj (.inr (.inl 1))).comp P
  let amp:U×(ℝ×V)→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ _ _).comp R
  let θ:=k • ContinuousLinearMap.pi (fun i:Ix3=>
      (ContinuousLinearMap.proj (.inr (.inr i))).comp P)
  let u:=ContinuousLinearMap.pi (fun i:Ix3=>
      (EuclideanSpace.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp R))
  (γ.prod ((q.prod s).prod amp)).prod (θ.prod u)

theorem c30rTod5_literal_joint_primitive_reads_only_the_same_actual_annular_fields_and_the_independent_slope
    (k a:ℝ)(f:U)(v:V):
    c30rTod5WireJointPrimitive k (f,a,v)=
      (((fun i j=>f (.inl (i,j))),((f (.inr (.inl 0)),f (.inr (.inl 1))),a)),
        ((fun i=>k*f (.inr (.inr i))),(fun i=>v i))) :=by
  rfl

theorem c30rTod5_the_genuine_joint_primitive_uses_only_the_true_coefficient_jets_and_the_unscaled_independent_slope
    {I:Type*}(f:I→V→U)(a:I→ℝ)(k C:ℝ)(C0:0≤C)
    (S:∀i,ContDiffOn ℝ ∞ (f i) (ball (0:V) 2))
    (B:∀i x,x∈ball (0:V) 2→∀n≤2,‖iteratedFDeriv ℝ n (f i) x‖≤C):
    let O:=(ball (0:V) 2)×ˢ(ball (0:V) 1)
    let P:=fun (i:I) (z:V×V)=>c30rTod5WireJointPrimitive k (f i z.1,a i,z.2)
    ∃ D≥1,(∀i,ContDiffOn ℝ ∞ (P i) O) ∧
      ∀i z,z∈O→∀n:ℕ,1≤n→n≤2→‖iteratedFDeriv ℝ n (P i) z‖≤D^n:=by
  intro O P
  let L:=c30rTod5WireJointPrimitive k
  let K:=max 1 C
  let D:=max 1 (‖L‖*K)
  let f₁:V×V→L[ℝ]V:=ContinuousLinearMap.fst ℝ _ _
  let g₁:V×V→L[ℝ]V:=ContinuousLinearMap.snd ℝ _ _
  let H(i:I):V×V→U×(ℝ×V):=fun z=>(f i (f₁ z),a i,g₁ z)
  have K1:1≤K:=le_max_left _ _
  have D1:1≤D:=le_max_left _ _
  have Ln:∀z:V×V,‖f₁ z‖≤‖z‖:=fun _=>le_max_left _ _
  have Lm:∀z:V×V,‖g₁ z‖≤‖z‖:=fun _=>le_max_right _ _
  have fa(i:I)(z:V×V)(hz:z∈O):ContDiffAt ℝ ∞ (f i) (f₁ z):=
    (S i).contDiffAt (isOpen_ball.mem_nhds hz.1)
  have HS(i:I)(z:V×V)(hz:z∈O):ContDiffAt ℝ ∞ (H i) z:=
    ((fa i z hz).comp z f₁.contDiff.contDiffAt).prodMk (contDiffAt_const.prodMk g₁.contDiff.contDiffAt)
  have hF(i:I)(z:V×V)(hz:z∈O)(n:ℕ)(n2:n≤2):
      ‖iteratedFDeriv ℝ n (f i∘f₁) z‖≤K:=by
    let W:=f₁ ⁻¹' ball (0:V) 2
    have Wo:IsOpen W:=isOpen_ball.preimage f₁.continuous
    have zw:z∈W:=hz.1
    have CR:ContDiffAt ℝ ∞ (f i∘f₁) z:=(fa i z hz).comp z f₁.contDiff.contDiffAt
    rw [←iteratedFDerivWithin_eq_iteratedFDeriv Wo.uniqueDiffOn (CR.of_le (by simp)) zw,
      f₁.iteratedFDerivWithin_comp_right (S i) isOpen_ball.uniqueDiffOn Wo.uniqueDiffOn zw (by simp),
      iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn ((fa i z hz).of_le (by simp)) hz.1]
    apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans K1)
    intro m
    have h:‖iteratedFDeriv ℝ n (f i) (f₁ z) (fun j=>f₁ (m j))‖≤C*∏j,‖f₁ (m j)‖:=
      ((iteratedFDeriv ℝ n (f i) (f₁ z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (B i _ hz.1 n n2) (by positivity))
    have pps(S:Finset (Fin n)):(∏j∈S,‖f₁ (m j)‖)≤∏j∈S,‖m j‖:=by
      classical
      induction S using Finset.induction_on with
      | empty=>simp
      | @insert i S h IH=>
        rw [Finset.prod_insert h,Finset.prod_insert h]
        exact mul_le_mul (Ln (m i)) IH (by positivity) (norm_nonneg _)
    have pp:(∏j:Fin n,‖f₁ (m j)‖)≤∏j:Fin n,‖m j‖:=pps Finset.univ
    exact h.trans (mul_le_mul (le_max_right _ _) pp (by positivity) (zero_le_one.trans K1))
  have gF(z:V×V)(n:ℕ)(n1:1≤n)(n2:n≤2):‖iteratedFDeriv ℝ n (fun z=>g₁ z) z‖≤K:=by
    have no:n=1 ∨ n=2:=by omega
    rcases no with rfl|rfl
    · rw [norm_iteratedFDeriv_one,g₁.hasFDerivAt.fderiv]
      exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simpa only [one_mul] using Lm)).trans K1
    · have fg:fderiv ℝ (fun z=>g₁ z)=(fun _=>g₁):=funext (fun _=>g₁.hasFDerivAt.fderiv)
      have fg₂:fderiv ℝ (fun _ : V×V=>g₁) z=0:=(hasFDerivAt_const g₁ z).fderiv
      rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,fg,fg₂,norm_zero]
      exact zero_le_one.trans K1
  refine ⟨D,D1,fun i z hz=>(L.contDiff.contDiffAt.comp z (HS i z hz)).contDiffWithinAt,?_⟩
  intro i z hz n n1 n2
  have ca:ContDiffAt ℝ ∞ (fun _ : V×V=>a i) z:=contDiffAt_const
  have aF:‖iteratedFDeriv ℝ n (fun _ : V×V=>a i) z‖≤K:=by
    rw [iteratedFDeriv_const_of_ne (Nat.ne_of_gt n1),Pi.zero_apply,norm_zero]
    exact zero_le_one.trans K1
  have pair:‖iteratedFDeriv ℝ n (H i) z‖≤K:=
    actualOuter_uniform_native_pair_jet_budget (f i∘f₁) (fun z=>(a i,g₁ z)) z n K
      ((fa i z hz).comp z f₁.contDiff.contDiffAt) (ca.prodMk g₁.contDiff.contDiffAt)
      (hF i z hz n n2)
      (actualOuter_uniform_native_pair_jet_budget (fun _=>a i) g₁ z n K ca g₁.contDiff.contDiffAt aF (gF z n n1 n2))
  change ‖iteratedFDeriv ℝ n (L∘H i) z‖≤D^n
  rw [L.iteratedFDeriv_comp_left (HS i z hz) (i:=n) (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (zero_le_one.trans D1) _)
  intro m
  change ‖L (iteratedFDeriv ℝ n (H i) z m)‖≤D^n*∏j,‖m j‖
  calc
    _ ≤ ‖L‖*‖iteratedFDeriv ℝ n (H i) z m‖:=L.le_opNorm _
    _ ≤ ‖L‖*(K*∏j,‖m j‖):=mul_le_mul_of_nonneg_left
      (((iteratedFDeriv ℝ n (H i) z).le_opNorm m).trans
        (mul_le_mul_of_nonneg_right pair (by positivity))) (norm_nonneg _)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        ((pow_one D).symm.trans_le (pow_le_pow_right₀ D1 n1))) (by positivity)

#print axioms c30rTod5_literal_joint_primitive_reads_only_the_same_actual_annular_fields_and_the_independent_slope
#print axioms c30rTod5_the_genuine_joint_primitive_uses_only_the_true_coefficient_jets_and_the_unscaled_independent_slope
end
end EMClassification.Tod4

