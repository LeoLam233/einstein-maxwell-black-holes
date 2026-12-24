import TOD2_NORM_ORDINARY_TWO_JET_BUDGET_R2

/-! Finite coordinate contractions in the second physical
lapse jet. Every summand is read in the same actual germ. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option maxRecDepth 4250
set_option maxHeartbeats 2100000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => normActualOrdinaryPartial

theorem norm_actual_partial_finite_sum {ι : Type*} (s : Finset ι) (f : ι→E→ℝ)
    (x v : E) (h : ∀a∈s,DifferentiableAt ℝ (f a) x) :
    P (fun y=>∑a∈s,f a y) v x=∑a∈s,P (f a) v x := by
  have Q := congrArg (fun L:E→L[ℝ]ℝ=>L v) (fderiv_fun_sum h)
  simpa only [normActualOrdinaryPartial,_root_.sum_apply] using Q

theorem norm_actual_two_jet_finite_sum {ι : Type*}
    (s : Finset ι) (f : ι→E→ℝ) (W : ι→ℝ) (x u v : E) (w z : ℝ)
    (J : ∀a∈s,NormActualTwoJetBudget (f a) x u v (W a) w z) :
    NormActualTwoJetBudget (fun y=>∑a∈s,f a y) x u v (∑a∈s,W a) w z := by
  have reg : ContDiffAt ℝ 2 (fun y=>∑a∈s,f a y) x := by
    simpa only [Finset.sum_apply] using
      (ContDiffAt.sum (s:=s) (fun a ha=>(J a ha).reg))
  have first (d : E) :
      P (fun y=>∑a∈s,f a y) d x=∑a∈s,P (f a) d x :=
    norm_actual_partial_finite_sum s f x d (fun a ha=>(J a ha).reg.differentiableAt (by decide))
  have ev : ∀ᶠ y in 𝓝 x, ∀a∈s, ContDiffAt ℝ 1 (f a) y := by
    rw [s.eventually_all]
    exact fun a ha=>((J a ha).reg.of_le (by decide : (1:ℕ∞ω)≤2)).eventually (by decide)
  have eq : P (fun y=>∑a∈s,f a y) u=ᶠ[𝓝 x] (fun y=>∑a∈s,P (f a) u y) :=
    ev.mono (fun y h=>norm_actual_partial_finite_sum s f y u
      (fun a ha=>(h a ha).differentiableAt (by decide)))
  have readSecond : P (P (fun y=>∑a∈s,f a y) u) v x=∑a∈s,P (P (f a) u) v x :=
    (congrArg (fun L:E→L[ℝ]ℝ=>L v) eq.fderiv_eq).trans
      (norm_actual_partial_finite_sum s (fun a=>P (f a) u) x v
        (fun a ha=>norm_actual_ordinary_partial_C1 (f a) x u (J a ha).reg))
  refine ⟨reg,(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a ha=>(J a ha).val)),
    ?_,?_,?_⟩
  · rw [first,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a ha=>(J a ha).du))
  · rw [first,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a ha=>(J a ha).dv))
  · rw [readSecond,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a ha=>(J a ha).second))

theorem norm_actual_pair_polynomial_two_jets
    (h : E→Fin 3→Fin 3→ℝ) (q : Fin 4→E→ℝ) (x u v : E)
    (A B w z : ℝ) (a : 0≤A) (b : 0≤B) (w0 : 0≤w) (z0 : 0≤z) (wz : w^2≤z)
    (H : ∀i j:Fin 3,NormActualTwoJetBudget (fun y=>h y i j) x u v A w z)
    (Q : ∀i:Fin 4,NormActualTwoJetBudget (q i) x u v B w z) :
    NormActualTwoJetBudget (fun y=>q 0 y*q 0 y-
      ∑i:Fin 3,∑j:Fin 3,h y i j*q i.succ y*q j.succ y)
      x u v (4*B*B+9*(4*(4*A*B)*B)) w z := by
  have square := (Q 0).mul b b w0 z0 wz (Q 0)
  have product (i j : Fin 3) :=
    ((H i j).mul a b w0 z0 wz (Q i.succ)).mul (by positivity : 0≤4*A*B) b w0 z0 wz (Q j.succ)
  have inner (i : Fin 3) := norm_actual_two_jet_finite_sum Finset.univ
    (fun j y=>h y i j*q i.succ y*q j.succ y) (fun _=>4*(4*A*B)*B) x u v w z
    (fun j _=>product i j)
  have outer := norm_actual_two_jet_finite_sum Finset.univ
    (fun i y=>∑j:Fin 3,h y i j*q i.succ y*q j.succ y)
    (fun _=>∑_j:Fin 3,4*(4*A*B)*B) x u v w z (fun i _=>inner i)
  have total := square.add outer.neg
  simpa only [←sub_eq_add_neg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,show (3:ℝ)*(3*(4*(4*A*B)*B))=9*(4*(4*A*B)*B) by ring] using total

end
end EMClassification
#print axioms EMClassification.norm_actual_two_jet_finite_sum
#print axioms EMClassification.norm_actual_pair_polynomial_two_jets

