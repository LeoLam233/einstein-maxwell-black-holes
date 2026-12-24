import integration_tod3.RestActualInnerCollarCutoffProduction

/-! Genuine compact companions for every actual inner exhaustion
cut. The test equal to one on the target derivative's support is
produced from the *same* escaping coordinate. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem RestMassActualEscapingCollar.companion_is_smooth_and_compact
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (n : ℕ) :
    restActualSpatialWrittenSmooth A (P.bandCompanion n) ∧
      HasCompactSupport (fun x=>P.bandCompanion n x*P.bandCompanion n x) := by
  classical
  let a := P.base+(n:ℝ)
  let ψ := fun s=>actualMPRadialRise (a-1) a s*(1-actualMPRadialRise (a+1) (a+2) s)
  have al : a-1<a := sub_lt_self _ zero_lt_one
  have ar : a+1<a+2 := by linarith
  have b0 : P.base-1≤a-1 := by unfold a; linarith only [show 0≤(n:ℝ) from Nat.cast_nonneg n]
  have c : ContDiff ℝ ∞ ψ := (actual_MP_rise_smooth _ _).mul
    (contDiff_const.sub (actual_MP_rise_smooth _ _))
  have below (s : ℝ) (h : s<a-1) : ψ s=0 := by
    unfold ψ
    rw [actual_MP_rise_zero _ _ _ al h.le,zero_mul]
  refine ⟨P.paste_written_smooth ψ (a-1) 0 b0 c below,?_⟩
  let K := {x | x∈P.U ∧ P.σ x∈Icc (a-1) (a+2)}
  have Kc : IsCompact K := P.compactBand (a-1) (a+2) b0 (by linarith)
  have off (x : Y) (hx : x∉K) : P.bandCompanion n x=0 := by
    by_cases h : x∈P.U
    · change P.paste ψ 0 x=0
      rw [show P.paste ψ 0 x=ψ (P.σ x) from ite_eq_left h]
      by_cases hr : a-1≤P.σ x
      · have t : a+2≤P.σ x := (lt_of_not_ge (fun H=>hx ⟨h,hr,H⟩)).le
        unfold ψ
        rw [actual_MP_rise_one _ _ _ ar t,sub_self,mul_zero]
      · exact below _ (lt_of_not_ge hr)
    · exact ite_eq_right h
  apply Kc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Kc.isClosed
  intro x hx
  by_contra h
  apply hx
  change P.bandCompanion n x*P.bandCompanion n x=0
  rw [off x h,zero_mul]

theorem RestMassActualEscapingCollar.same_companion_equals_one_on_actual_cutoff_derivative
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (n : ℕ) (x : Y) :
    P.bandCompanion n x=1 ∨ restMassActualAtlasCotangent A (P.exhaustionCut n) x=0 := by
  classical
  let a := P.base+(n:ℝ)
  let k := actualMPRadialRise a (a+1)
  let φ := P.exhaustionCut n
  let e := A.chart x
  let z := e x
  let g := P.σ ∘ e.symm
  let u := φ ∘ e.symm
  have s := A.memSource x
  have zT := e.map_source s
  have xz : e.symm z=x := e.left_inv s
  have Ea : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have F := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds zT)
    have J := F.tendsto
    change Tendsto e.symm (𝓝 z) (𝓝 (e.symm z)) at J
    rw [xz] at J
    exact J
  have za : g z=P.σ x := congrArg P.σ xz
  by_cases X : x∈P.U
  · by_cases H : P.σ x∈Icc a (a+1)
    · left
      change P.paste (fun s=>actualMPRadialRise (a-1) a s*(1-actualMPRadialRise (a+1) (a+2) s)) 0 x=1
      rw [show P.paste _ 0 x=_ from ite_eq_left X]
      rw [actual_MP_rise_one _ _ _ (sub_lt_self _ zero_lt_one) H.1,
        actual_MP_rise_zero _ _ _ (by linarith) H.2,sub_zero,one_mul]
    · right
      have hs : e.symm z∈P.U := xz.symm ▸ X
      have Dg := (P.localSmooth x z zT hs).differentiableAt (by simp)
      have q : u=ᶠ[𝓝 z](fun w=>1-k (g w)) :=
        (Ea.eventually (P.openU.mem_nhds X)).mono (fun w hw=>ite_eq_left hw)
      have H0 : deriv k (g z)=0 := by
        rw [za]
        exact actual_MP_rise_deriv_off_shell a (a+1) (P.σ x) (lt_add_of_pos_right _ zero_lt_one) H
      have K := ((actual_MP_rise_smooth a (a+1)).differentiable (by simp) (g z)).hasDerivAt
      have D := K.hasFDerivAt.comp z Dg.hasFDerivAt
      have R : fderiv ℝ (k ∘ g) z=0 := by
        have S : fderiv ℝ (k ∘ g) z= (ContinuousLinearMap.toSpanSingleton ℝ (deriv k (g z))).comp (fderiv ℝ g z) := D.fderiv
        rw [S,H0]
        apply ContinuousLinearMap.ext
        intro r
        change (fderiv ℝ g z r)*0=0
        exact mul_zero _
      have Q : fderiv ℝ (fun w=>1-k (g w)) z=0-fderiv ℝ (k ∘ g) z :=
        ((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) z).sub (D.differentiableAt.hasFDerivAt)).fderiv
      have d : fderiv ℝ u z=0 := by
        rw [q.fderiv_eq]
        change fderiv ℝ (fun w=>1-k (g w)) z=_ at Q
        rw [Q,R,sub_zero]
      funext i
      change fderiv ℝ u z (endUnitAxis i)=0
      rw [d,_root_.zero_apply]
  · right
    have a0 : P.base-1≤a := by unfold a; linarith only [show 0≤(n:ℝ) from Nat.cast_nonneg n]
    have J : φ=ᶠ[𝓝 x](fun _=>(1:ℝ)) :=
      P.paste_is_locally_constant_below_band (fun r=>1-actualMPRadialRise a (a+1) r) a 1 a0
        (fun r hr=>by rw [actual_MP_rise_zero _ _ _ (lt_add_of_pos_right _ zero_lt_one) hr.le,sub_zero])
        x (fun T=>X T.1)
    have M : u=ᶠ[𝓝 z](fun _=>(1:ℝ)) := J.comp_tendsto Ea
    funext i
    change fderiv ℝ u z (endUnitAxis i)=0
    rw [M.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) z).fderiv,_root_.zero_apply]

#print axioms RestMassActualEscapingCollar.companion_is_smooth_and_compact
#print axioms RestMassActualEscapingCollar.same_companion_equals_one_on_actual_cutoff_derivative
end
end EMClassification.Tod3.RestHarmonic
