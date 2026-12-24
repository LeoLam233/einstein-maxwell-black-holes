import C30RTod5TheGenuinePhysicalAngularTrialSpaceGivesOneNonzeroWeakDensityThroughItsOwnFiniteChartPartitionR3
import C30RTod5TheFiniteActualWeightedAngleColumnsCollectOneHilbertGradientAndDriftWithoutChangingThePhysicalTrialNorm
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Topology
open scoped Topology ENNReal BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "ν" => actualNHScreenSquareMeasure 0 0
local notation "Lν" => Lp ℝ 2 ν

/-- The two Hilbert columns of each genuine screen are collected with
the common original measured scalar norm. The derivative prices are
those of the actual returned localized trial, so finite solvability
and compactness use one and the same vector in the original L². -/
theorem c30rTod5_the_actual_two_column_angular_energies_and_measured_native_returns_give_a_unit_weak_solution
    {Y E I T:Type*} [MeasurableSpace Y][NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I]
    (μ:Measure Y)(A:E→ₗᵢ[ℝ]Lp ℝ 2 μ)
    (G₀ G₁ K₀ K₁:I→E→ₗ[ℝ]Lν)(C₀ C₁:I→ℝ)
    (p₀:∀i,0≤C₀ i)(p₁:∀i,0≤C₁ i)
    (k₀:∀i u,‖K₀ i u‖≤C₀ i*‖u‖)(k₁:∀i u,‖K₁ i u‖≤C₁ i*‖u‖)
    (one:E)(oneNZ:one≠0)(g₀:∀i,G₀ i one=0)(g₁:∀i,G₁ i one=0)
    (w:T→E)(test:T→Lp ℝ 2 μ→L[ℝ]ℝ)
    (tr:∀u t,test t (A u)=∑i,
      (inner ℝ (G₀ i u+K₀ i u) (G₀ i (w t))+inner ℝ (G₁ i u+K₁ i u) (G₁ i (w t))))
    (loc:I→E→Lν)(back:I→Lν→L[ℝ]Lp ℝ 2 μ)
    (patch:∀u,∑i,back i (loc i u)=A u)
    (B P R:I→ℝ)(bb:∀i u,‖loc i u‖≤B i*‖u‖)(pp:∀i,0≤P i)(rp:∀i,0≤R i)
    (f:I→E→Ω→ℝ)(fs:∀i u,ContDiff ℝ ∞ (f i u))
    (repr:∀i u,(loc i u:Ω→ℝ)=ᵐ[ν] f i u)
    (raw:∀i u,(∫ z,(fderiv ℝ (f i u) z (1,0))^2 ∂ν)+
       (∫ z,(fderiv ℝ (f i u) z (0,1))^2 ∂ν)≤
          P i*(‖G₀ i u‖^2+‖G₁ i u‖^2)+R i*‖u‖^2) :
    ∃ v:Lp ℝ 2 μ,‖v‖=1∧∀t,test t v=0 := by
  classical
  let J:=Fin 2 × I
  let L:J→Type _:=fun _=>Lν
  let g:∀j:J,E→ₗ[ℝ]L j:=fun j=>if j.1=0 then G₀ j.2 else G₁ j.2
  let k:∀j:J,E→ₗ[ℝ]L j:=fun j=>if j.1=0 then K₀ j.2 else K₁ j.2
  let c:J→ℝ:=fun j=>if j.1=0 then C₀ j.2 else C₁ j.2
  let D:=Real.sqrt (∑j:J,c j^2)
  let G:=c30rTod5FiniteActualAngularHilbertColumns g
  let K:=c30rTod5FiniteActualAngularHilbertColumns k
  have cj(j:J):0≤c j:=by
    by_cases h:j.1=0 <;> simp only [c,h,ite_true,ite_false] <;> first | exact p₀ j.2 | exact p₁ j.2
  have kj(j:J)(u:E):‖k j u‖≤c j*‖u‖:=by
    by_cases h:j.1=0 <;> simp only [k,c,h,ite_true,ite_false] <;> first | exact k₀ j.2 u | exact k₁ j.2 u
  have gj(j:J):g j one=0:=by
    by_cases h:j.1=0 <;> simp only [g,h,ite_true,ite_false] <;> first | exact g₀ j.2 | exact g₁ j.2
  obtain ⟨Gzero,Dp,Kb,pair,onecol⟩:=
    c30rTod5_the_actual_finite_family_of_weighted_native_columns_has_the_exact_whole_physical_hilbert_energy_and_drift_bound
      g k c cj kj one gj
  have tr'(u:E)(t:T):test t (A u)=inner ℝ (G u+K u) (G (w t)):=by
    rw [pair u (w t),tr,Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib]
    simp [g,k]
  let fx:=fun i u (x y:ℝ)=>fderiv ℝ (f i u) (x,y) (1,0)
  let fy:=fun i u (x y:ℝ)=>fderiv ℝ (f i u) (x,y) (0,1)
  have init(i:I)(u:E):Continuous (fun z:Ω=>f i u (z.1,z.2)):=(fs i u).continuous
  have sx(i:I)(u:E):Continuous (fun z:Ω=>fx i u z.1 z.2):=
    (((fs i u).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  have sy(i:I)(u:E):Continuous (fun z:Ω=>fy i u z.1 z.2):=
    (((fs i u).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  have dx(i:I)(u:E)(x y:ℝ):HasDerivAt (fun t=>f i u (t,y)) (fx i u x y) x:=by
    have D₁:HasDerivAt (fun t:ℝ=>(t,y)) ((1:ℝ),(0:ℝ)) x:=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact (((fs i u).differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt x D₁
  have dy(i:I)(u:E)(x y:ℝ):HasDerivAt (fun t=>f i u (x,t)) (fy i u x y) y:=by
    have D₁:HasDerivAt (fun t:ℝ=>(x,t)) ((0:ℝ),(1:ℝ)) y:=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact (((fs i u).differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt y D₁
  let W:=fun i=>2*P i*D^2+R i
  have Wp(i:I):0≤W i:=add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pp i)) (sq_nonneg _)) (rp i)
  have en(i:I)(u:E)(one':‖u‖=1)(bd:‖G u‖≤D):
      (∫ z,(fx i u z.1 z.2)^2 ∂ν)+(∫ z,(fy i u z.1 z.2)^2 ∂ν)≤W i:=by
    have q₀:‖G₀ i u‖^2≤‖G u‖^2:=by simpa [g,G] using onecol ((0:Fin 2),i) u
    have q₁:‖G₁ i u‖^2≤‖G u‖^2:=by simpa [g,G] using onecol ((1:Fin 2),i) u
    have b₂:‖G u‖^2≤D^2:=pow_le_pow_left₀ (norm_nonneg _) bd _
    refine (raw i u).trans ?_
    rw [one',one_pow,mul_one]
    calc
      _ ≤ P i*(D^2+D^2)+R i := add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add (q₀.trans b₂) (q₁.trans b₂)) (pp i)) le_rfl
      _ = W i := by dsimp only [W];ring
  exact c30rTod5_the_same_physical_angular_trial_space_and_its_local_energy_returns_give_one_unit_weak_density
    μ A G K one oneNZ Gzero D Dp Kb w test tr' (fun _=>0) (fun _=>0) B W Wp
    (fun u i=>loc i u) back patch (fun i u x y=>f i u (x,y)) fx fy init sx sy dx dy
    (fun i u=>repr i u) (fun i u h _=>by simpa only [h,mul_one] using bb i u) en

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_two_column_angular_energies_and_measured_native_returns_give_a_unit_weak_solution