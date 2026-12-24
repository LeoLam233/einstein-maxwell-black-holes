import C30RTod5TheSameActualExtremeMetricWordRatesGiveUniformFullTwoDerivativeOperatorsOnItsOwnCompactComparisonWindow
import Mathlib.Analysis.Calculus.ContDiff.Bounds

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
theorem c30rTod5_one_fixed_smooth_coordinate_read_and_weight_preserve_the_same_actual_material_two_jet_reserve_on_a_compact_buffer
    (Q:ℝ→E→ℝ)(Ψ:E→E)(w:E→ℝ)(U V K L:Set E)
    (Uo:IsOpen U)(Vo:IsOpen V)(Kc:IsCompact K)(KU:K⊆U)(LV:L⊆V)
    (ψS:ContDiffOn ℝ ∞ Ψ U)(wS:ContDiffOn ℝ ∞ w U)
    (uv:MapsTo Ψ U V)(kl:MapsTo Ψ K L)
    (η C:ℝ)(C0:0≤C)(qS:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (Q ε) V)
    (paid:∀ε∈Ioo (0:ℝ) η,∀n:ℕ,n≤2→∀y∈L,‖iteratedFDeriv ℝ n (Q ε) y‖≤C):
    ∃B≥0,∀ε∈Ioo (0:ℝ) η,∀n:ℕ,n≤2→∀x∈K,
      ‖iteratedFDeriv ℝ n (fun x=>w x*Q ε (Ψ x)) x‖≤B:=by
  obtain ⟨D,D1,Dp⟩:=c30rTod5_fixed_smooth_reader_has_one_uniform_compact_two_jet_bound Ψ U K Uo Kc KU ψS
  obtain ⟨A,A1,Ap⟩:=c30rTod5_fixed_smooth_reader_has_one_uniform_compact_two_jet_bound w U K Uo Kc KU wS
  have D0:0≤D:=zero_le_one.trans D1
  have A0:0≤A:=zero_le_one.trans A1
  let G:=2*C*D^2
  have G0:0≤G:=mul_nonneg (mul_nonneg (by norm_num) C0) (sq_nonneg _)
  let B:=4*A*G
  refine ⟨B,mul_nonneg (mul_nonneg (by norm_num) A0) G0,?_⟩
  intro ε hε n hn x hx
  have xU:x∈U:=KU hx
  have xV:Ψ x∈V:=uv xU
  have xL:Ψ x∈L:=kl hx
  let F: E→ℝ := Q ε∘Ψ
  have FS:ContDiffOn ℝ ∞ F U:=(qS ε hε).comp ψS uv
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
      (((qS ε hε).contDiffAt (Vo.mem_nhds xV)).of_le (by simp)) xV]
    exact paid ε hε i hi (Ψ x) xL
  have fw(i:ℕ)(hi:i≤2):‖iteratedFDerivWithin ℝ i F U x‖≤G:=by
    have hc:‖iteratedFDerivWithin ℝ i (Q ε∘Ψ) U x‖≤(i.factorial:ℝ)*C*D^i:=
      norm_iteratedFDerivWithin_comp_le (qS ε hε) ψS (by simp)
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
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_smooth_coordinate_read_and_weight_preserve_the_same_actual_material_two_jet_reserve_on_a_compact_buffer
