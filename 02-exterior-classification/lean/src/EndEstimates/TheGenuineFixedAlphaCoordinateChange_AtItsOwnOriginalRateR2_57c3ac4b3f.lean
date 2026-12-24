import C30RTod5TheSameNativeFixedAlphaCoordinateChangePaysOneActualTwoJetReserveForTheWholeJointScaleAndSharpParameterFamilyR2
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

private theorem fixedCompactDerivativePrices6 {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    (g:E→Y)(U K:Set E)(o:IsOpen U)(kc:IsCompact K)(sub:K⊆U)(sm:ContDiffOn ℝ ∞ g U)(n:ℕ):
    ∃b≥1,∀i:ℕ,i≤n→∀x∈K,‖iteratedFDeriv ℝ i g x‖≤b:=by
  have ex(i:Fin (n+1)):∃C≥0,∀x∈K,‖iteratedFDeriv ℝ i.val g x‖≤C:=by
    have cc:=((ContinuousOn.continuousOn_iteratedFDeriv sm o (by simp : (i.val:ℕ∞ω)≤∞)).norm).mono sub
    obtain ⟨C,bd⟩:=kc.bddAbove_image cc
    exact ⟨max C 0,le_max_right _ _,fun x hx=>(bd (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  choose C Cp pay using ex
  refine ⟨1+∑i,C i,le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>Cp i)),?_⟩
  intro j hj x hx
  let i:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
  exact (pay i x hx).trans ((Finset.single_le_sum (fun k _=>Cp k) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

private theorem weightedRealChartAllJets6 {ι:Type*}
    (f:ι→E→ℝ)(Ψ:E→E)(w:E→ℝ)(U V K L:Set E)
    (Uo:IsOpen U)(Vo:IsOpen V)(Kc:IsCompact K)(KU:K⊆U)
    (sm:ContDiffOn ℝ ∞ Ψ U)(ws:ContDiffOn ℝ ∞ w U)
    (uv:MapsTo Ψ U V)(kl:MapsTo Ψ K L)(p:ι→ℝ)(pp:∀e,0≤p e)
    (fs:∀e,ContDiffOn ℝ ∞ (f e) V)(n:ℕ)
    (paid:∀i:ℕ,i≤n→∃b≥0,∀e y,y∈L→‖iteratedFDeriv ℝ i (f e) y‖≤b*p e):
    ∃B≥0,∀e x,x∈K→‖iteratedFDeriv ℝ n (fun y=>w y*f e (Ψ y)) x‖≤B*p e:=by
  obtain ⟨D,D1,Dp⟩:=fixedCompactDerivativePrices6 Ψ U K Uo Kc KU sm n
  obtain ⟨A,A1,Ap⟩:=fixedCompactDerivativePrices6 w U K Uo Kc KU ws n
  choose c cp cpay using (fun i:Fin (n+1)=>paid i.val (Nat.lt_succ_iff.mp i.isLt))
  let C:=∑i,c i
  have C0:0≤C:=Finset.sum_nonneg (fun i _=>cp i)
  let scale(j:ℕ):ℝ:=(j.factorial:ℝ)*C*D^j
  let B:=∑j∈Finset.range (n+1),((n.choose j:ℝ)*A)*scale (n-j)
  have D0:=zero_le_one.trans D1
  have A0:=zero_le_one.trans A1
  have spos(j:ℕ):0≤scale j:=mul_nonneg (mul_nonneg (Nat.cast_nonneg _) C0) (pow_nonneg D0 _)
  refine ⟨B,Finset.sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) A0) (spos _)),?_⟩
  intro e x hx
  have xU:=KU hx
  have xV:=uv xU
  let F:=f e∘Ψ
  have sF:ContDiffOn ℝ ∞ F U:=(fs e).comp sm uv
  have wW(i:ℕ)(hi:i≤n):‖iteratedFDerivWithin ℝ i w U x‖≤A:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((ws.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
    exact Ap i hi x hx
  have ψW(i:ℕ)(il : (1:ℕ) ≤ i)(hi:i≤n):‖iteratedFDerivWithin ℝ i Ψ U x‖≤D^i:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((sm.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
    exact (Dp i hi x hx).trans (by simpa only [pow_one] using (pow_le_pow_right₀ D1 il))
  have fW(i:ℕ)(hi:i≤n):‖iteratedFDerivWithin ℝ i (f e) V (Ψ x)‖≤C*p e:=by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Vo.uniqueDiffOn (((fs e).contDiffAt (Vo.mem_nhds xV)).of_le (by simp)) xV]
    let j:Fin (n+1):=⟨i,Nat.lt_succ_of_le hi⟩
    exact (cpay j e (Ψ x) (kl hx)).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _=>cp k) (Finset.mem_univ j)) (pp e))
  have FW(i:ℕ)(hi:i≤n):‖iteratedFDerivWithin ℝ i F U x‖≤scale i*p e:=by
    have bd:‖iteratedFDerivWithin ℝ i (f e∘Ψ) U x‖≤(i.factorial:ℝ)*(C*p e)*D^i:=
      norm_iteratedFDerivWithin_comp_le (fs e) sm (by simp) Vo.uniqueDiffOn Uo.uniqueDiffOn uv xU
        (fun j hj=>fW j (hj.trans hi)) (fun j jl hj=>ψW j jl (hj.trans hi))
    exact bd.trans_eq (by dsimp only [scale];ring)
  have sw:ContDiffOn ℝ ∞ (fun y=>w y*F y) U:=ws.mul sF
  change ‖iteratedFDeriv ℝ n (fun y=>w y*F y) x‖≤B*p e
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((sw.contDiffAt (Uo.mem_nhds xU)).of_le (by simp)) xU]
  apply (norm_iteratedFDerivWithin_mul_le ws sF Uo.uniqueDiffOn xU (by simp : (n:ℕ∞ω)≤∞)).trans
  dsimp only [B]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j hj=>?_ )
  have h:j≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (wW j h) (Nat.cast_nonneg _))
    (FW _ (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) A0)).trans_eq (by ring)

end
end EMClassification.Tod4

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

/-- Compare the physical transformed metric on the actual composed writer
with the full, likewise pulled-back model, not just their time or radial
entries. The rate and parameter family are the original ones. -/
theorem c30rTod6_the_real_fixed_alpha_change_preserves_the_full_linear_extreme_metric_remainder_in_every_order_in_its_own_yet_unrescaled_angular_room
    {ι:Type*}(g:ι→MetricField M)(X:ι→E→M)(G₀:ι→E→Matrix Ix4 Ix4 ℝ)
    (a:OpenPartialHomeomorph Y A)(Φ:Y×ℝ→Y)(k:ℝ)
    (Fs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (U V K L:Set E)(Uo:IsOpen U)(Vo:IsOpen V)(Kc:IsCompact K)(KU:K⊆U)
    (Ur:U⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ k)
    (rate:ι→ℝ)(rp:∀e,0≤rate e):
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ k
    let Q:=fun e=>restMassActualNativeSpacetimeTensorPull (X e) (g e)
    let G:=fun e=>restMassActualNativeSpacetimeTensorPull (X e∘Ψ) (g e)
    let J : E→Matrix Ix4 Ix4 ℝ:=fun (z:E)(i j:Ix4)=>fderiv ℝ Ψ z (eAxis j) i
    MapsTo Ψ U V→MapsTo Ψ K L→
    (∀e:ι,∀i j,ContDiffOn ℝ ∞ (fun y=>Q e y i j-G₀ e y i j) V)→
    (∀e:ι,∀y∈V,IsUnit (Q e y).det)→
    (∀i j:Ix4,∀n:ℕ,∃b≥0,∀e:ι,∀y∈L,‖iteratedFDeriv ℝ n (fun z=>Q e z i j-G₀ e z i j) y‖≤b*rate e)→
    ∀i j:Ix4,∀n:ℕ,∃b≥0,∀e:ι,∀x∈K,
      ‖iteratedFDeriv ℝ n (fun z=>G e z i j-((J z).transpose*G₀ e (Ψ z)*J z) i j) x‖≤b*rate e:=by
  intro Ψ Q G J uv kl qsm qu paid i j n
  obtain ⟨_,_,ps,_,_,_,_⟩:=
    c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius a Φ k Fs as bs zero add
  have sm:ContDiffOn ℝ ∞ Ψ U:=ps.mono Ur
  have js(r s:Ix4):ContDiffOn ℝ ∞ (fun y=>J y r s) U:=
    (axisRead r).contDiff.comp_contDiffOn ((sm.fderiv_of_isOpen Uo (by simp)).clm_apply contDiffOn_const)
  let T:=fun (e:ι)(r s:Ix4)(y:E)=>(J y r i*J y s j)*(Q e (Ψ y) r s-G₀ e (Ψ y) r s)
  have ts(e:ι)(r s:Ix4):ContDiffOn ℝ ∞ (T e r s) U:=((js r i).mul (js s j)).mul ((qsm e r s).comp sm uv)
  have prices(r s:Ix4):∃b≥0,∀e x,x∈K→‖iteratedFDeriv ℝ n (T e r s) x‖≤b*rate e:=
    weightedRealChartAllJets6 (fun e y=>Q e y r s-G₀ e y r s) Ψ (fun y=>J y r i*J y s j) U V K L Uo Vo Kc KU sm
      ((js r i).mul (js s j)) uv kl rate rp (fun e=>qsm e r s) n (fun j _=>paid r s j)
  choose b b₀ bp using prices
  refine ⟨∑r,∑s,b r s,Finset.sum_nonneg (fun r _=>Finset.sum_nonneg (fun s _=>b₀ r s)),?_⟩
  intro e x hx
  have same(y:E)(hy:y∈U):G e y i j-((J y).transpose*G₀ e (Ψ y)*J y) i j=∑r:Ix4,∑s:Ix4,T e r s y:=by
    have z:=c30rTod5_the_original_fixed_alpha_pullback_preserves_its_genuine_native_inverse_time_margin
      (g e) (X e) a Φ k Fs as bs zero add y (Ur hy) (qu e (Ψ y) (uv hy))
    have read:=congrArg (fun F:Matrix Ix4 Ix4 ℝ=>F i j) z.2.2.1
    change G e y i j=((J y).transpose*Q e (Ψ y)*J y) i j at read
    calc
      _=((J y).transpose*(Q e (Ψ y)-G₀ e (Ψ y))*J y) i j:=by rw [read,Matrix.mul_sub,Matrix.sub_mul];rfl
      _=_:=by
        simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro r _
        apply Finset.sum_congr rfl;intro s _
        simp only [Matrix.sub_apply,T];ring
  have eq:(fun y=>G e y i j-((J y).transpose*G₀ e (Ψ y)*J y) i j)=ᶠ[𝓝 x](fun y=>∑r:Ix4,∑s:Ix4,T e r s y):=
    (Uo.eventually_mem (KU hx)).mono (fun y hy=>same y hy)
  rw [(eq.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds]
  have m(r s:Ix4):ContDiffAt ℝ n (T e r s) x:=
    ((ts e r s).contDiffAt (Uo.mem_nhds (KU hx))).of_le (by simp)
  have m₁(r:Ix4):ContDiffAt ℝ n (fun y=>∑s:Ix4,T e r s y) x:=
    ((ContDiffOn.sum (fun s (_:s∈(Finset.univ:Finset Ix4))=>ts e r s)).contDiffAt (Uo.mem_nhds (KU hx))).of_le (by simp)
  have inner(r:Ix4):iteratedFDeriv ℝ n (fun y=>∑s:Ix4,T e r s y) x=∑s:Ix4,iteratedFDeriv ℝ n (T e r s) x:=
    iteratedFDeriv_fun_sum_apply (fun s _=>m r s)
  rw [iteratedFDeriv_fun_sum_apply (fun r _=>m₁ r)]
  simp_rw [inner]
  calc
    _≤∑r:Ix4,‖∑s:Ix4,iteratedFDeriv ℝ n (T e r s) x‖:=norm_sum_le _ _
    _≤∑r:Ix4,∑s:Ix4,b r s*rate e:=Finset.sum_le_sum (fun r _=>(norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _=>bp r s e x hx)))
    _=_:=by simp only [Finset.sum_mul]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_real_fixed_alpha_change_preserves_the_full_linear_extreme_metric_remainder_in_every_order_in_its_own_yet_unrescaled_angular_room
