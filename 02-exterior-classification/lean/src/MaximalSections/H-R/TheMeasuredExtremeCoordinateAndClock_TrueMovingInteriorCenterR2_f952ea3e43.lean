import C30RTod5TheSameActualExtremeFixedAlphaPullbackKeepsTheOriginalCompleteMetricTwoJetOnEveryCompactBufferedComparisonRoomR2
import C30RTod5TheRadiallyCorrectedOriginalClockAndItsSameFixedRetainedPhysicalTensorPayTheEntireWeightedJetReserveBeforeAnyGraphR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "D" => @normActualOrdinaryPartial E _ _

/-- A single collection of measured metric and clock jets is enough even
when the genuine comparison clock is translated across a positive
physical annulus. Neither family is differentiated in its index. -/
theorem c30rTod5_one_measured_spacetime_and_clock_jet_price_is_a_uniform_weighted_reserve_at_all_real_old_graph_centers
    {I:Type*}(G:I→Cov2)(φ:I→E→ℝ)(F:Set I)(K:I→Set E)(U:Set E)(Uo:IsOpen U)(ku:∀e,K e⊆U)
    (B b C L:ℝ)(B0:0≤B)(b0:0≤b)(C0:0≤C)(Lp:0<L)
    (gs:∀e∈F,∀i j,ContDiffOn ℝ ∞ (fun x=>G e x i j) U)
    (gP:∀e∈F,∀i j,∀n:ℕ,n≤2→∀x∈K e,
      ‖iteratedFDeriv ℝ n (fun y=>G e y i j) x‖≤B)
    (inv:∀e∈F,∀x∈K e,graphMatrixPrice (G e x)⁻¹ b)
    (clock:∀e∈F,∀x∈K e,L≤graphActualClockSquare (G e) (φ e) x)
    (d₀:∀e∈F,∀x∈K e,∀i:Ix4,|graphActualClockCovector (φ e) x i|≤C)
    (d₁:∀e∈F,∀x∈K e,∀i j:Ix4,
      |D (fun z=>graphActualClockCovector (φ e) z i) (eAxis j) x|≤C)
    (d₂:∀e∈F,∀x∈K e,∀i j k:Ix4,
      |D (D (fun z=>graphActualClockCovector (φ e) z i) (eAxis j)) (eAxis k) x|≤C):
    ∃a≥0,∀e∈F,∀x∈K e,C30RLead14OriginalWeightedReserve (G e) (φ e) x a b C L:=by
  let R:=1+∑i:Ix4,‖eAxis i‖
  have R1:1≤R:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>norm_nonneg _))
  have R0:0≤R:=zero_le_one.trans R1
  have r(i:Ix4):‖eAxis i‖≤R:=
    (Finset.single_le_sum (fun i _=>norm_nonneg (eAxis i)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let a:=B*R^2
  have a0:0≤a:=mul_nonneg B0 (sq_nonneg _)
  have vB:B≤a:=by
    have z:1≤R^2:=one_le_pow₀ R1
    calc
      B=B*1:=by ring
      _≤B*R^2:=mul_le_mul_of_nonneg_left z B0
  have gd₀(e:I)(he:e∈F)(x:E)(hx:x∈K e):graphMatrixPrice (G e x) a:=by
    intro i j
    have H:=gP e he i j 0 (by norm_num) x hx
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at H
    exact H.trans vB
  have gd₁(e:I)(he:e∈F)(x:E)(hx:x∈K e)(i:Ix4):
      graphMatrixPrice (graphMetricD (G e) x (eAxis i)) a:=by
    intro j k
    let f:=fun y=>G e y j k
    have H:‖fderiv ℝ f x‖≤B:=by simpa only [f,norm_iteratedFDeriv_one] using gP e he j k 1 (by norm_num) x hx
    change |fderiv ℝ f x (eAxis i)|≤a
    rw [←Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm _).trans ((mul_le_mul H (r i) (norm_nonneg _) B0).trans
      (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using (pow_le_pow_right₀ R1 (show 1≤ (2:ℕ) by norm_num))) B0))
  have gd₂(e:I)(he:e∈F)(x:E)(hx:x∈K e)(i l:Ix4):
      graphMatrixPrice (graphMetricDD (G e) x (eAxis i) (eAxis l)) a:=by
    intro j k
    let f:=fun y=>G e y j k
    let spin:=fun y=>fderiv ℝ f y (eAxis i)
    have fs:ContDiffAt ℝ ∞ f x:=(gs e he j k).contDiffAt (Uo.mem_nhds (ku e hx))
    have H:‖iteratedFDeriv ℝ 2 f x‖≤B:=gP e he j k 2 le_rfl x hx
    have d:ContDiffAt ℝ 1 (fderiv ℝ f) x:=fs.fderiv_right (m:=1) (by simp)
    let ev:=ContinuousLinearMap.apply ℝ ℝ (eAxis i)
    have deriv:HasFDerivAt spin (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x:=
      ev.hasFDerivAt.comp x (d.differentiableAt one_ne_zero).hasFDerivAt
    have same:fderiv ℝ spin x (eAxis l)=iteratedFDeriv ℝ 2 f x ![eAxis l,eAxis i]:=by
      rw [deriv.fderiv,iteratedFDeriv_two_apply]
      rfl
    change |fderiv ℝ spin x (eAxis l)|≤a
    rw [same,←Real.norm_eq_abs]
    apply (ContinuousMultilinearMap.le_opNorm _ _).trans
    have Q:∏j:Fin 2,‖(![eAxis l,eAxis i]:Fin 2→E) j‖≤R^2:=by
      simpa [Fin.prod_univ_two,pow_two] using mul_le_mul (r l) (r i) (norm_nonneg _) R0
    exact mul_le_mul H Q (Finset.prod_nonneg (fun z _=>norm_nonneg _)) B0
  refine ⟨a,a0,?_⟩
  intro e he x hx
  exact ⟨a0,b0,C0,Lp,clock e he x hx,gd₀ e he x hx,inv e he x hx,gd₁ e he x hx,gd₂ e he x hx,
    d₀ e he x hx,d₁ e he x hx,d₂ e he x hx⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_measured_spacetime_and_clock_jet_price_is_a_uniform_weighted_reserve_at_all_real_old_graph_centers
