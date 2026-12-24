import C30RTod5EveryFixedSmoothCoordinateAndPhysicalJacobianWeightPreservesTheOriginalUniformTwoJetReserveR2
import C30RTod5TheActualFixedAlphaExtremeCoordinatePullRetainsItsOwnFourLorentzSlotsAndTheSameInverseClock

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,A)
variable {M Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace Y][ChartedSpace A Y][IsManifold I₂ ∞ Y]

/-- The fixed-alpha metric is the physical pull of the same old Lorentz 
tensor, not a frozen proxy. An epsilon-independent smooth angular map 
and its true Jacobian preserve all component norms through order two. -/
theorem c30rTod5_the_same_original_fixed_alpha_spacetime_pull_has_one_uniform_two_jet_price_on_each_compact_comparison_window
    (g:MetricField M)(X:ℝ→E→M)(a:OpenPartialHomeomorph Y A)(Φ:Y×ℝ→Y)(k:ℝ)
    (Fs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (U V K L:Set E)(Uo:IsOpen U)(Vo:IsOpen V)(Kc:IsCompact K)(KU:K⊆U)(LV:L⊆V)
    (Ur:U⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ k)
    (η C:ℝ)(C0:0≤C):
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ k
    let Q:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) g
    let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε∘Ψ) g
    MapsTo Ψ U V→MapsTo Ψ K L→
    (∀ε∈Ioo (0:ℝ) η,∀i j,ContDiffOn ℝ ∞ (fun x=>Q ε x i j) V)→
    (∀ε∈Ioo (0:ℝ) η,∀y∈V,IsUnit (Q ε y).det)→
    (∀ε∈Ioo (0:ℝ) η,∀i j,∀n:ℕ,n≤2→∀y∈L,
      ‖iteratedFDeriv ℝ n (fun x=>Q ε x i j) y‖≤C)→
    ∃B≥0,∀ε∈Ioo (0:ℝ) η,∀i j,∀n:ℕ,n≤2→∀x∈K,
      ‖iteratedFDeriv ℝ n (fun x=>G ε x i j) x‖≤B:=by
  intro Ψ Q G uv kl qsm qu paid
  obtain ⟨_,_,ps,_,_,_,_⟩:=
    c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
      a Φ k Fs as bs zero add
  have sm:ContDiffOn ℝ ∞ Ψ U:=ps.mono Ur
  let J:E→Matrix Ix4 Ix4 ℝ:=fun z i j=>fderiv ℝ Ψ z (eAxis j) i
  have js(i j:Ix4):ContDiffOn ℝ ∞ (fun x=>J x i j) U:=
    (axisRead i).contDiff.comp_contDiffOn ((sm.fderiv_of_isOpen Uo (by simp)).clm_apply contDiffOn_const)
  let T:=fun (ε:ℝ) (i j r s:Ix4) (x:E)=> (J x r i*J x s j)*Q ε (Ψ x) r s
  have ts(ε:ℝ)(he:ε∈Ioo (0:ℝ) η)(i j r s:Ix4):ContDiffOn ℝ ∞ (T ε i j r s) U:=
    ((js r i).mul (js s j)).mul ((qsm ε he r s).comp sm uv)
  have vals(i j r s:Ix4):∃b≥0,∀ε∈Ioo (0:ℝ) η,∀n:ℕ,n≤2→∀x∈K,
      ‖iteratedFDeriv ℝ n (T ε i j r s) x‖≤b:=
    c30rTod5_one_fixed_smooth_coordinate_read_and_weight_preserve_the_same_actual_material_two_jet_reserve_on_a_compact_buffer
      (fun ε x=>Q ε x r s) Ψ (fun x=>J x r i*J x s j) U V K L
      Uo Vo Kc KU LV sm ((js r i).mul (js s j)) uv kl η C C0
      (fun ε he=>qsm ε he r s) (fun ε he=>paid ε he r s)
  choose b b0 bp using vals
  let B:=∑i:Ix4,∑j:Ix4,∑r:Ix4,∑s:Ix4,b i j r s
  have B0:0≤B:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>
    Finset.sum_nonneg (fun r _=>Finset.sum_nonneg (fun s _=>b0 i j r s))))
  refine ⟨B,B0,?_⟩
  intro ε he i j n hn x hx
  have mx:x∈U:=KU hx
  have same(y:E)(hy:y∈U):G ε y i j=∑r:Ix4,∑s:Ix4,T ε i j r s y:=by
    have z:=c30rTod5_the_original_fixed_alpha_pullback_preserves_its_genuine_native_inverse_time_margin
      g (X ε) a Φ k Fs as bs zero add y (Ur hy) (qu ε he (Ψ y) (uv hy))
    have a:=congrArg (fun F:Matrix Ix4 Ix4 ℝ=>F i j) z.2.2.1
    change G ε y i j=((J y).transpose*Q ε (Ψ y)*J y) i j at a
    rw [a]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _=>Finset.sum_congr rfl (fun s _=>?_))
    simp only [T]
    ring
  have agree:(fun y=>G ε y i j)=ᶠ[𝓝 x](fun y=>∑r:Ix4,∑s:Ix4,T ε i j r s y):=
    (Uo.eventually_mem mx).mono (fun y hy=>same y hy)
  have ej:iteratedFDeriv ℝ n (fun y=>G ε y i j) x=
      iteratedFDeriv ℝ n (fun y=>∑r:Ix4,∑s:Ix4,T ε i j r s y) x:=
    (agree.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds
  rw [ej]
  have Cc(r:Ix4):ContDiffOn ℝ ∞ (fun y=>∑s:Ix4,T ε i j r s y) U:=
    ContDiffOn.sum (fun s _=>ts ε he i j r s)
  have smx(r:Ix4):ContDiffAt ℝ n (fun y=>∑s:Ix4,T ε i j r s y) x:=
    (Cc r).contDiffAt (Uo.mem_nhds mx)|>.of_le (by simp)
  have tmx(r s:Ix4):ContDiffAt ℝ n (T ε i j r s) x:=
    (ts ε he i j r s).contDiffAt (Uo.mem_nhds mx)|>.of_le (by simp)
  have out:iteratedFDeriv ℝ n (fun y=>∑r:Ix4,∑s:Ix4,T ε i j r s y) x =
      ∑r:Ix4,∑s:Ix4,iteratedFDeriv ℝ n (T ε i j r s) x:=by
    rw [iteratedFDeriv_fun_sum_apply (fun r _=>smx r)]
    refine Finset.sum_congr rfl (fun r _=>?_ )
    exact iteratedFDeriv_fun_sum_apply (fun s _=>tmx r s)
  rw [out]
  calc
    _≤∑r:Ix4,‖∑s:Ix4,iteratedFDeriv ℝ n (T ε i j r s) x‖:=
      norm_sum_le _ _
    _≤∑r:Ix4,∑s:Ix4,b i j r s:=Finset.sum_le_sum (fun r _=>
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _=>bp i j r s ε he n hn x hx)))
    _≤B:=(Finset.single_le_sum
      (fun k _=>Finset.sum_nonneg (fun r _=>Finset.sum_nonneg (fun s _=>b0 i k r s)))
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>
        Finset.sum_nonneg (fun r _=>Finset.sum_nonneg (fun s _=>b0 k l r s)))) (Finset.mem_univ i))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_fixed_alpha_spacetime_pull_has_one_uniform_two_jet_price_on_each_compact_comparison_window
