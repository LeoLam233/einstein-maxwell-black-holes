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

/-- The actual two-jet bounds of the original fixed-alpha physical
metric and one fixed smooth temporal function supply the complete
uniform weighted comparison reserve. The physical positive-scale
family is not required to extend smoothly in the scale parameter. -/
theorem c30rTod5_the_uniform_true_two_jet_and_inverse_bounds_of_the_fixed_alpha_writer_pay_every_original_weighted_slot_of_its_actual_fixed_clock
    (G:ℝ→Cov2)(φ:E→ℝ)(K U:Set E)(Kc:IsCompact K)(Uo:IsOpen U)(ku:K⊆U)
    (η B b L:ℝ)(B0:0≤B)(b0:0≤b)(Lp:0<L)
    (cs:ContDiffOn ℝ ∞ φ U)
    (gs:∀ε∈Ioo (0:ℝ) η,∀i j,ContDiffOn ℝ ∞ (fun x=>G ε x i j) U)
    (gP:∀ε∈Ioo (0:ℝ) η,∀i j,∀n:ℕ,n≤2→∀x∈K,
      ‖iteratedFDeriv ℝ n (fun y=>G ε y i j) x‖≤B)
    (inv:∀ε∈Ioo (0:ℝ) η,∀x∈K,graphMatrixPrice (G ε x)⁻¹ b)
    (clock:∀ε∈Ioo (0:ℝ) η,∀x∈K,L≤graphActualClockSquare (G ε) φ x):
    ∃a C:ℝ,0≤a∧0≤C∧∀ε∈Ioo (0:ℝ) η,∀x∈K,
      C30RLead14OriginalWeightedReserve (G ε) φ x a b C L:=by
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
  have gd₀(e:ℝ)(he:e∈Ioo (0:ℝ) η)(x:E)(hx:x∈K):graphMatrixPrice (G e x) a:=by
    intro i j
    have H:=gP e he i j 0 (by norm_num) x hx
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at H
    exact H.trans vB
  have gd₁(e:ℝ)(he:e∈Ioo (0:ℝ) η)(x:E)(hx:x∈K)(i:Ix4):
      graphMatrixPrice (graphMetricD (G e) x (eAxis i)) a:=by
    intro j k
    let f:=fun y=>G e y j k
    have H:‖fderiv ℝ f x‖≤B:=by simpa only [f,norm_iteratedFDeriv_one] using gP e he j k 1 (by norm_num) x hx
    change |fderiv ℝ f x (eAxis i)|≤a
    rw [←Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm _).trans ((mul_le_mul H (r i) (norm_nonneg _) B0).trans
      (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using (pow_le_pow_right₀ R1 (show 1≤ (2:ℕ) by norm_num))) B0))
  have gd₂(e:ℝ)(he:e∈Ioo (0:ℝ) η)(x:E)(hx:x∈K)(i l:Ix4):
      graphMatrixPrice (graphMetricDD (G e) x (eAxis i) (eAxis l)) a:=by
    intro j k
    let f:=fun y=>G e y j k
    let spin:=fun y=>fderiv ℝ f y (eAxis i)
    have fs:ContDiffAt ℝ ∞ f x:=(gs e he j k).contDiffAt (Uo.mem_nhds (ku hx))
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
  have derivative(f:E→ℝ)(fC:ContDiffOn ℝ ∞ f U)(i:Ix4):
      ContDiffOn ℝ ∞ (D f (eAxis i)) U:=
    (fC.fderiv_of_isOpen Uo (by simp)).clm_apply contDiffOn_const
  let clock₀:=fun i x=>graphActualClockCovector φ x i
  have cS(i:Ix4):ContDiffOn ℝ ∞ (clock₀ i) U:=derivative φ cs i
  have cbound(f:E→ℝ)(fC:ContDiffOn ℝ ∞ f U):∃C≥0,∀x∈K,|f x|≤C:=by
    obtain ⟨M,h⟩:=Kc.bddAbove_image (fC.continuousOn.abs.mono ku)
    exact ⟨max 0 M,le_max_left _ _,fun x hx=>(h (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩
  choose A A0 Az using fun i:Ix4=>cbound (clock₀ i) (cS i)
  choose B₁ B₁0 Bz using fun i r:Ix4=>cbound (D (clock₀ i) (eAxis r)) (derivative _ (cS i) r)
  choose C₂ C₂0 Cz using fun i r k:Ix4=>cbound (D (D (clock₀ i) (eAxis r)) (eAxis k))
    (derivative _ (derivative _ (cS i) r) k)
  let A₀:=∑i:Ix4,A i
  let A₁:=∑i:Ix4,∑r:Ix4,B₁ i r
  let A₂:=∑i:Ix4,∑r:Ix4,∑k:Ix4,C₂ i r k
  have s0:0≤A₀:=Finset.sum_nonneg (fun i _=>A0 i)
  have s1:0≤A₁:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun r _=>B₁0 i r))
  have s2:0≤A₂:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun r _=>Finset.sum_nonneg (fun k _=>C₂0 i r k)))
  let C:=A₀+A₁+A₂
  have C0:0≤C:=add_nonneg (add_nonneg s0 s1) s2
  refine ⟨a,C,a0,C0,?_⟩
  intro e he x hx
  refine ⟨a0,b0,C0,Lp,clock e he x hx,gd₀ e he x hx,inv e he x hx,gd₁ e he x hx,gd₂ e he x hx,?_,?_,?_⟩
  · intro i
    exact (Az i x hx).trans ((Finset.single_le_sum (fun j _=>A0 j) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_right s1).trans (le_add_of_nonneg_right s2)))
  · intro i r
    exact (Bz i r x hx).trans ((Finset.single_le_sum (fun j _=>B₁0 i j) (Finset.mem_univ r)).trans
      ((Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun l _=>B₁0 j l)) (Finset.mem_univ i)).trans
        ((le_add_of_nonneg_left s0).trans (le_add_of_nonneg_right s2))))
  · intro i r k
    exact (Cz i r k x hx).trans ((Finset.single_le_sum (fun j _=>C₂0 i r j) (Finset.mem_univ k)).trans
      ((Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun l _=>C₂0 i j l)) (Finset.mem_univ r)).trans
        ((Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun l _=>Finset.sum_nonneg (fun m _=>C₂0 j l m)))
            (Finset.mem_univ i)).trans (le_add_of_nonneg_left (add_nonneg s0 s1)))))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_uniform_true_two_jet_and_inverse_bounds_of_the_fixed_alpha_writer_pay_every_original_weighted_slot_of_its_actual_fixed_clock
