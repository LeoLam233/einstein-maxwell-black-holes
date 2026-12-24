import C30RTod5TheSameActualExtremeFixedAlphaPullbackKeepsTheOriginalCompleteMetricTwoJetOnEveryCompactBufferedComparisonRoomR2

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

private theorem c30rTod5_fixed_smooth_reader_has_one_uniform_compact_two_jet_bound
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    (g:E→Y)(U K:Set E)(Uo:IsOpen U)(Kc:IsCompact K)(KU:K⊆U)(gs:ContDiffOn ℝ ∞ g U):
    ∃C≥1,∀n:ℕ,n≤2→∀x∈K,‖iteratedFDeriv ℝ n g x‖≤C:=by
  have H(i:Fin 3):∃C≥0,∀x∈K,‖iteratedFDeriv ℝ i.val g x‖≤C:=by
    have cc:ContinuousOn (fun x=>‖iteratedFDeriv ℝ i.val g x‖) K:=
      (ContinuousOn.continuousOn_iteratedFDeriv gs Uo (by simp : (i.val:ℕ∞ω)≤∞)).norm.mono KU
    obtain ⟨a,ha⟩:=Kc.bddAbove_image cc
    exact ⟨max 0 a,le_max_left _ _,fun x hx=>(ha (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩
  choose C C0 Hd using H
  let A:=1+∑i:Fin 3,C i
  have sum0:0≤∑i:Fin 3,C i:=Finset.sum_nonneg (fun i _=>C0 i)
  refine ⟨A,le_add_of_nonneg_right sum0,?_⟩
  intro n hn x hx
  let i:Fin 3:=⟨n,Nat.lt_succ_of_le hn⟩
  exact (Hd i x hx).trans ((Finset.single_le_sum (fun j _=>C0 j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (by norm_num : 0≤(1:ℝ))))

/-- A fixed smooth coordinate rechart and its fixed smooth matrix
coefficient preserve the uniform native two-jet reserve of the actual
parameterized material metric. This does not assert a smooth extension
of the material metric in the blowup parameter. -/
theorem c30rTod5_a_single_real_coordinate_rechart_and_its_physical_weight_pay_two_jets_for_an_arbitrary_indexed_family_before_its_member_is_chosen
    {ι:Type*}(Q:ι→E→ℝ)(Ψ:E→E)(w:E→ℝ)(U V K L:Set E)
    (Uo:IsOpen U)(Vo:IsOpen V)(Kc:IsCompact K)(KU:K⊆U)(LV:L⊆V)
    (ψS:ContDiffOn ℝ ∞ Ψ U)(wS:ContDiffOn ℝ ∞ w U)
    (uv:MapsTo Ψ U V)(kl:MapsTo Ψ K L)
    (C:ℝ)(C0:0≤C)(qS:∀ε:ι,ContDiffOn ℝ ∞ (Q ε) V)
    (paid:∀ε:ι,∀n:ℕ,n≤2→∀y∈L,‖iteratedFDeriv ℝ n (Q ε) y‖≤C):
    ∃B≥0,∀ε:ι,∀n:ℕ,n≤2→∀x∈K,
      ‖iteratedFDeriv ℝ n (fun x=>w x*Q ε (Ψ x)) x‖≤B:=by
  obtain ⟨D,D1,Dp⟩:=c30rTod5_fixed_smooth_reader_has_one_uniform_compact_two_jet_bound Ψ U K Uo Kc KU ψS
  obtain ⟨A,A1,Ap⟩:=c30rTod5_fixed_smooth_reader_has_one_uniform_compact_two_jet_bound w U K Uo Kc KU wS
  have D0:0≤D:=zero_le_one.trans D1
  have A0:0≤A:=zero_le_one.trans A1
  let G:=2*C*D^2
  have G0:0≤G:=mul_nonneg (mul_nonneg (by norm_num) C0) (sq_nonneg _)
  let B:=4*A*G
  refine ⟨B,mul_nonneg (mul_nonneg (by norm_num) A0) G0,?_⟩
  intro ε n hn x hx
  have xU:x∈U:=KU hx
  have xV:Ψ x∈V:=uv xU
  have xL:Ψ x∈L:=kl hx
  let F: E→ℝ := Q ε∘Ψ
  have FS:ContDiffOn ℝ ∞ F U:=(qS ε).comp ψS uv
  have aWithin(i:ℕ)(hi:i≤2):‖iteratedFDerivWithin ℝ i w U x‖≤A:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn
      ((wS.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
    exact Ap i hi x hx
  have ψWithin(i:ℕ)(hp:1≤ i)(hi:i≤2):‖iteratedFDerivWithin ℝ i Ψ U x‖≤D^i:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn
      ((ψS.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
    have hd:D^1≤D^i:=pow_le_pow_right₀ D1 hp
    exact (Dp i hi x hx).trans (by simpa only [pow_one] using hd)
  have qWithin(i:ℕ)(hi:i≤2):‖iteratedFDerivWithin ℝ i (Q ε) V (Ψ x)‖≤C:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Vo.uniqueDiffOn
      (((qS ε).contDiffAt (Vo.mem_nhds xV)).of_le (by simp)) xV]
    exact paid ε i hi (Ψ x) xL
  have fw(i:ℕ)(hi:i≤2):‖iteratedFDerivWithin ℝ i F U x‖≤G:=by
    have hc:‖iteratedFDerivWithin ℝ i (Q ε∘Ψ) U x‖≤(i.factorial:ℝ)*C*D^i:=
      norm_iteratedFDerivWithin_comp_le (qS ε) ψS (by simp)
        Vo.uniqueDiffOn Uo.uniqueDiffOn uv xU
        (fun q hq=>qWithin q (hq.trans hi)) (fun q hq hp=>ψWithin q hq (hp.trans hi))
    have p:(i.factorial:ℝ)≤2:=by interval_cases i <;> norm_num
    exact hc.trans (mul_le_mul (mul_le_mul_of_nonneg_right p C0) (pow_le_pow_right₀ D1 hi)
       (pow_nonneg D0 _) (mul_nonneg (by norm_num) C0))
  have wc:ContDiffOn ℝ ∞ (fun y=>w y*F y) U:=wS.mul FS
  change ‖iteratedFDeriv ℝ n (fun y=>w y*F y) x‖≤B
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn
    ((wc.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
  have l:=norm_iteratedFDerivWithin_mul_le wS FS Uo.uniqueDiffOn xU (by simp : (n:ℕ∞ω)≤∞)
  apply l.trans
  calc
    _≤∑i∈Finset.range (n+1),((n.choose i:ℝ)*A)*G:=by
      refine Finset.sum_le_sum (fun i hi=>?_ )
      have h:i≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (aWithin i (h.trans hn)) (Nat.cast_nonneg _))
        (fw (n-i) ((Nat.sub_le _ _).trans hn)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) A0)
    _≤B:=by
      interval_cases n <;> norm_num [B,Finset.sum_range_succ] <;> nlinarith [mul_nonneg A0 G0]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_single_real_coordinate_rechart_and_its_physical_weight_pay_two_jets_for_an_arbitrary_indexed_family_before_its_member_is_chosen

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
theorem c30rTod5_the_same_actual_fixed_alpha_rechart_pays_one_native_compact_two_jet_price_simultaneously_for_all_scales_and_selected_sharp_parameters
    {ι:Type*}(g:ι→MetricField M)(X:ι→E→M)(a:OpenPartialHomeomorph Y A)(Φ:Y×ℝ→Y)(k:ℝ)
    (Fs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (U V K L:Set E)(Uo:IsOpen U)(Vo:IsOpen V)(Kc:IsCompact K)(KU:K⊆U)(LV:L⊆V)
    (Ur:U⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ k)
    (C:ℝ)(C0:0≤C):
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ k
    let Q:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) (g ε)
    let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε∘Ψ) (g ε)
    MapsTo Ψ U V→MapsTo Ψ K L→
    (∀ε:ι,∀i j,ContDiffOn ℝ ∞ (fun x=>Q ε x i j) V)→
    (∀ε:ι,∀y∈V,IsUnit (Q ε y).det)→
    (∀ε:ι,∀i j,∀n:ℕ,n≤2→∀y∈L,
      ‖iteratedFDeriv ℝ n (fun x=>Q ε x i j) y‖≤C)→
    ∃B≥0,(∀ε:ι,∀i j,ContDiffOn ℝ ∞ (fun x=>G ε x i j) U) ∧
      ∀ε:ι,∀i j,∀n:ℕ,n≤2→∀x∈K,‖iteratedFDeriv ℝ n (fun x=>G ε x i j) x‖≤B:=by
  intro Ψ Q G uv kl qsm qu paid
  obtain ⟨_,_,ps,_,_,_,_⟩:=
    c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
      a Φ k Fs as bs zero add
  have sm:ContDiffOn ℝ ∞ Ψ U:=ps.mono Ur
  let J:E→Matrix Ix4 Ix4 ℝ:=fun z i j=>fderiv ℝ Ψ z (eAxis j) i
  have js(i j:Ix4):ContDiffOn ℝ ∞ (fun x=>J x i j) U:=
    (axisRead i).contDiff.comp_contDiffOn ((sm.fderiv_of_isOpen Uo (by simp)).clm_apply contDiffOn_const)
  let T:=fun (ε:ι) (i j r s:Ix4) (x:E)=> (J x r i*J x s j)*Q ε (Ψ x) r s
  have ts(ε:ι)(i j r s:Ix4):ContDiffOn ℝ ∞ (T ε i j r s) U:=
    ((js r i).mul (js s j)).mul ((qsm ε r s).comp sm uv)
  have vals(i j r s:Ix4):∃b≥0,∀ε:ι,∀n:ℕ,n≤2→∀x∈K,
      ‖iteratedFDeriv ℝ n (T ε i j r s) x‖≤b:=
    c30rTod5_a_single_real_coordinate_rechart_and_its_physical_weight_pay_two_jets_for_an_arbitrary_indexed_family_before_its_member_is_chosen
      (fun ε x=>Q ε x r s) Ψ (fun x=>J x r i*J x s j) U V K L
      Uo Vo Kc KU LV sm ((js r i).mul (js s j)) uv kl C C0
      (fun ε=>qsm ε r s) (fun ε=>paid ε r s)
  choose b b0 bp using vals
  let B:=∑i:Ix4,∑j:Ix4,∑r:Ix4,∑s:Ix4,b i j r s
  have B0:0≤B:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>
    Finset.sum_nonneg (fun r _=>Finset.sum_nonneg (fun s _=>b0 i j r s))))
  have same(ε:ι)(i j:Ix4)(y:E)(hy:y∈U):G ε y i j=∑r:Ix4,∑s:Ix4,T ε i j r s y:=by
    have z:=c30rTod5_the_original_fixed_alpha_pullback_preserves_its_genuine_native_inverse_time_margin
      (g ε) (X ε) a Φ k Fs as bs zero add y (Ur hy) (qu ε (Ψ y) (uv hy))
    have a:=congrArg (fun F:Matrix Ix4 Ix4 ℝ=>F i j) z.2.2.1
    change G ε y i j=((J y).transpose*Q ε (Ψ y)*J y) i j at a
    rw [a]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _=>Finset.sum_congr rfl (fun s _=>?_))
    simp only [T]
    ring
  have smooth(ε:ι)(i j:Ix4):ContDiffOn ℝ ∞ (fun x=>G ε x i j) U:=by
    have inner(r:Ix4):ContDiffOn ℝ ∞ (fun y=>∑s:Ix4,T ε i j r s y) U:=
      ContDiffOn.sum (fun s _=>ts ε i j r s)
    have all:ContDiffOn ℝ ∞ (fun y=>∑r:Ix4,∑s:Ix4,T ε i j r s y) U:=
      ContDiffOn.sum (fun r _=>inner r)
    exact all.congr (fun y hy=>same ε i j y hy)
  refine ⟨B,B0,smooth,?_⟩
  intro ε i j n hn x hx
  have mx:x∈U:=KU hx
  have agree:(fun y=>G ε y i j)=ᶠ[𝓝 x](fun y=>∑r:Ix4,∑s:Ix4,T ε i j r s y):=
    (Uo.eventually_mem mx).mono (fun y hy=>same ε i j y hy)
  have ej:iteratedFDeriv ℝ n (fun y=>G ε y i j) x=
      iteratedFDeriv ℝ n (fun y=>∑r:Ix4,∑s:Ix4,T ε i j r s y) x:=
    (agree.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds
  rw [ej]
  have Cc(r:Ix4):ContDiffOn ℝ ∞ (fun y=>∑s:Ix4,T ε i j r s y) U:=
    ContDiffOn.sum (fun s _=>ts ε i j r s)
  have smx(r:Ix4):ContDiffAt ℝ n (fun y=>∑s:Ix4,T ε i j r s y) x:=
    (Cc r).contDiffAt (Uo.mem_nhds mx)|>.of_le (by simp)
  have tmx(r s:Ix4):ContDiffAt ℝ n (T ε i j r s) x:=
    (ts ε i j r s).contDiffAt (Uo.mem_nhds mx)|>.of_le (by simp)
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
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _=>bp i j r s ε n hn x hx)))
    _≤B:=(Finset.single_le_sum
      (fun k _=>Finset.sum_nonneg (fun r _=>Finset.sum_nonneg (fun s _=>b0 i k r s)))
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>
        Finset.sum_nonneg (fun r _=>Finset.sum_nonneg (fun s _=>b0 k l r s)))) (Finset.mem_univ i))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_fixed_alpha_rechart_pays_one_native_compact_two_jet_price_simultaneously_for_all_scales_and_selected_sharp_parameters
