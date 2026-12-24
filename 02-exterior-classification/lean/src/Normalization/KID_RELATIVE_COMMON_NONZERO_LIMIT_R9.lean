import TOD2_NORM_KID_RELATIVE_TAIL_ABSORPTION
import TOD2_NORM_ACTUAL_KID_UNIFORM_RAY_GROWTH_R2
import TOD2_NORM_TRUE_COMMON_RADIAL_LIMIT_R5

/-! C30R L383–390 without a logarithmic auxiliary unknown.
Relative transport gives a uniform Cauchy estimate and the
same endpoint estimate forces the common Tlim to be nonzero. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4270
set_option maxHeartbeats 2700000

theorem norm_KID_actual_relative_common_nonzero_limit
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E→F) (R₀ α C : ℝ) (ha : 0<α) (hC : 0≤C)
    (e a b : E) (he : ‖e‖=1) (han : a≠0) (hbn : b≠0) (hab : inner ℝ a b=0)
    (all : ∀x:E,R₀<‖x‖→ContDiffAt ℝ 1 T x ∧
      ‖fderiv ℝ T x‖≤C*‖x‖^(-1-α:ℝ)*‖T x‖)
    (nz : ∀x:E,R₀<‖x‖→T x≠0) :
    ∃R>R₀,0<R ∧ ∃B≥0,∃Tlim:F,Tlim≠0 ∧
      (∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>T (r • u)) atTop (𝓝 Tlim)) ∧
      (∀x:E,2*R≤‖x‖→‖T x-Tlim‖≤(C*B/α)*‖x‖^(-α:ℝ)) ∧
      (∀x:E,R≤‖x‖→‖T x‖≤B) := by
  obtain ⟨R,R₀R,hR,small⟩ := norm_KID_pick_absorption_radius α C R₀ ha
  have small2 : C*(R^(-α:ℝ)/α)≤1/2 := by
    have U := Real.rpow_nonneg hR.le (-α)
    have V := mul_nonneg (sq_nonneg C) (div_nonneg U ha.le)
    have W := mul_nonneg hC U
    nlinarith only [small,V,W]
  let Ray := fun (u:E) (t:ℝ)=>T (t • u)
  let D := fun (u:E) (t:ℝ)=>fderiv ℝ T (t • u) u
  have dat (u:E) (hu:‖u‖=1) := norm_KID_actual_directed_ray_data T (fun _=> (0:ℝ))
    R₀ R α C R₀R hR (fun x hx=>⟨⟨(all x hx).1,contDiffAt_const⟩,
      by simpa only [norm_zero,mul_zero,zero_add] using (all x hx).2,
      by change ‖fderiv ℝ (Function.const E (0:ℝ)) x‖≤_; rw [fderiv_const];change ‖(0:E→L[ℝ]ℝ)‖≤_; rw [norm_zero]; positivity⟩) u hu
  have bound (u:E) (hu:‖u‖=1) : (∀t≥R,‖Ray u t‖≤2*‖Ray u R‖) ∧
      ∀z:F,Tendsto (Ray u) atTop (𝓝 z)→‖Ray u R‖≤2*‖z‖ := by
    have H := dat u hu
    exact norm_KID_relative_limit_preserves_initial_nonzero (Ray u) (D u) R α C hR ha hC small2
      H.1.1 H.2.1.1 (fun t ht=>(H.2.2.1 t ht).1)
      (fun t ht=>by simpa only [Function.comp_apply,norm_zero,mul_zero,zero_add] using (H.2.2.2 t ht).1)
  let sph := Metric.sphere (0:E) 1
  have in_sphere (u:E) : u∈sph↔‖u‖=1 := by simp [sph]
  have rad (u:E) (hu : ‖u‖=1) (r:ℝ) (hr:0<r) : ‖r • u‖=r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
  have ct : ContinuousOn (fun u:E=>‖Ray u R‖) sph := by
    intro u hu
    have hu' := (in_sphere u).mp hu
    have p : R₀<‖R • u‖ := by rw [rad u hu' R hR];exact R₀R
    have c : Continuous (fun u:E=>R • u) := continuous_const.smul continuous_id
    exact (((all (R • u) p).1.continuousAt.comp c.continuousAt).norm).continuousWithinAt
  obtain ⟨p,hp,maxP⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
      (show sph.Nonempty from ⟨e,(in_sphere e).mpr he⟩) ct
  let B := 2*‖Ray p R‖
  have hB : 0≤B := by dsimp [B];positivity
  have U (u : E) (hu : ‖u‖=1) (t:ℝ) (ht:R≤t) : ‖Ray u t‖≤B :=
    ((bound u hu).1 t ht).trans (mul_le_mul_of_nonneg_left (maxP ((in_sphere u).mpr hu)) (by norm_num))
  have loc (x:E) (hx:R≤‖x‖) : ‖T x‖≤B := by
    let r := ‖x‖
    let u := r⁻¹ • x
    have rp := hR.trans_le hx
    have n : ‖u‖=1 := by
      dsimp [u]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
      exact inv_mul_cancel₀ rp.ne'
    have z : r • u=x := by dsimp [u];rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
    have H := U u n r hx
    change ‖T (r • u)‖≤B at H
    rwa [z] at H
  have reach (u:E) (hu:‖u‖=1) (r s:ℝ) (hr:R≤r) (hs:r≤s) :
      ‖T (r • u)-T (s • u)‖≤(C*B/α)*r^(-α:ℝ) := by
    have H := dat u hu
    have inc : Icc r s⊆Ici R := fun _ v=>hr.trans v.1
    have slope (t : ℝ) (ht : t∈Icc r s) : ‖D u t‖≤C*B*t^(-1-α:ℝ) := by
      have tR := hr.trans ht.1
      have w := (H.2.2.2 t tR).1
      have w2 : ‖D u t‖≤C*t^(-1-α:ℝ)*‖Ray u t‖ := by
        simpa only [Function.comp_apply,norm_zero,mul_zero,zero_add] using w
      exact w2.trans ((mul_le_mul_of_nonneg_left (U u hu t tR)
        (mul_nonneg hC (Real.rpow_nonneg (hR.trans_le tR).le _))).trans_eq (by ring))
    have q := original_killing_radial_skew_variation (Ray u) (D u) α r s C B ha
      (hR.trans_le hr) hC hB (H.1.1.mono inc) (H.2.1.1.mono inc)
      (fun t ht=>(H.2.2.1 t (hr.trans ht.1.le)).1) slope r ⟨le_rfl,hs⟩ s ⟨hs,le_rfl⟩
    exact q.trans_eq (by ring)
  obtain ⟨Tlim,L,dec⟩ := norm_true_radial_common_limit T e a b (C*B) (C*B/α) R α hR ha
    (mul_nonneg hC hB) he han hbn hab reach (fun x hx=>⟨(all x (R₀R.trans_le hx)).1,
      ((all x (R₀R.trans_le hx)).2.trans (mul_le_mul_of_nonneg_left (loc x hx)
        (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)))).trans_eq (by ring)⟩)
  have is_nonzero : Tlim≠0 := by
    have bnd := (bound e he).2 Tlim (L e he)
    have z : Ray e R≠0 := nz (R • e) (by rw [rad e he R hR];exact R₀R)
    intro q
    rw [q,norm_zero,mul_zero] at bnd
    exact (not_lt_of_ge bnd) (norm_pos_iff.mpr z)
  exact ⟨R,R₀R,hR,B,hB,Tlim,is_nonzero,L,dec,loc⟩

end
end EMClassification
#print axioms EMClassification.norm_KID_actual_relative_common_nonzero_limit

