import TOD2_NORM_ACTUAL_KID_UNIFORM_RAY_GROWTH_R2
import TOD2_NORM_TRUE_COMMON_RADIAL_LIMIT_R5

/-! Actual analytic route to the common asymptotic Killing
skew matrix. The transport is evaluated on the same far end;
annular comparison gives one limit, not one per ray. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4320
set_option maxHeartbeats 2700000

theorem norm_KID_actual_common_skew_limit
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (T : E→F) (L : E→G) (R₀ α C : ℝ) (ha : 0<α) (hC : 0≤C)
    (e a b : E) (he : ‖e‖=1) (han : a≠0) (hbn : b≠0) (hab : inner ℝ a b=0)
    (all : ∀x:E,R₀<‖x‖→
      (ContDiffAt ℝ 1 T x ∧ ContDiffAt ℝ 1 L x) ∧
      ‖fderiv ℝ T x‖≤C*‖L x‖+C*‖x‖^(-1-α:ℝ)*‖T x‖ ∧
      ‖fderiv ℝ L x‖≤C*‖x‖^(-2-α:ℝ)*‖T x‖+C*‖x‖^(-1-α:ℝ)*‖L x‖) :
    ∃R>R₀, 0<R ∧ ∃B≥0, ∃Llim:G,
      (∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>L (r • u)) atTop (𝓝 Llim)) ∧
      (∀x:E,2*R≤‖x‖→‖L x-Llim‖≤(C*B/α)*‖x‖^(-α:ℝ)) ∧
      (∀x:E,R≤‖x‖→‖T x‖/‖x‖+‖L x‖≤B) := by
  obtain ⟨R,R₀R,hR,B,B0,bound⟩ := norm_KID_uniform_same_end_ray_growth T L R₀ α C ha hC e he all
  have loc (x : E) (hx : R≤‖x‖) : ‖T x‖/‖x‖+‖L x‖≤B := by
    let r := ‖x‖
    let u := r⁻¹ • x
    have rp : 0<r := hR.trans_le hx
    have n : ‖u‖=1 := by
      dsimp [u]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
      exact inv_mul_cancel₀ rp.ne'
    have eq : r • u=x := by
      dsimp [u]
      rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
    have z := bound u n r hx
    rw [eq] at z
    exact z
  have deriv(x : E) (hx : R≤‖x‖) :
      ‖fderiv ℝ L x‖≤C*B*‖x‖^(-1-α:ℝ) := by
    let r := ‖x‖
    have rp : 0<r := hR.trans_le hx
    have pow : r^(-2-α:ℝ)=r^(-1-α:ℝ)/r := by
      rw [div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add rp]
      congr 1
      ring
    calc
      _ ≤ C*r^(-2-α:ℝ)*‖T x‖+C*r^(-1-α:ℝ)*‖L x‖ := (all x (R₀R.trans_le hx)).2.2
      _ = (C*r^(-1-α:ℝ))*(‖T x‖/r+‖L x‖) := by rw [pow];ring
      _ ≤ (C*r^(-1-α:ℝ))*B := mul_le_mul_of_nonneg_left (loc x hx)
        (mul_nonneg hC (Real.rpow_nonneg rp.le _))
      _ = _ := by ring
  have reach (u:E) (hu:‖u‖=1) (r s:ℝ) (hr:R≤r) (hs:r≤s) :
      ‖L (r • u)-L (s • u)‖≤(C*B/α)*r^(-α:ℝ) := by
    let D := fun t:ℝ=>fderiv ℝ L (t • u) u
    have H := norm_KID_actual_directed_ray_data T L R₀ r α C (R₀R.trans_le hr) (hR.trans_le hr) all u hu
    have inc : Icc r s⊆Ici r := fun _ x=>x.1
    have price (t : ℝ) (hx : t∈Icc r s) : ‖D t‖≤C*B*t^(-1-α:ℝ) := by
      have rp : 0<t := (hR.trans_le hr).trans_le hx.1
      have z : ‖t • u‖=t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,hu,mul_one]
      have w : R≤‖t • u‖ := by rw [z];exact hr.trans hx.1
      have p := deriv (t • u) w
      rw [z] at p
      have q := (fderiv ℝ L (t • u)).le_opNorm u
      rw [hu,mul_one] at q
      exact q.trans p
    have q := original_killing_radial_skew_variation (fun t:ℝ=>L (t • u)) D
      α r s C B ha (hR.trans_le hr) hC B0 (H.1.2.mono inc) (H.2.1.2.mono inc)
      (fun t ht=>(H.2.2.1 t ht.1.le).2) price r ⟨le_rfl,hs⟩ s ⟨hs,le_rfl⟩
    exact q.trans_eq (by ring)
  obtain ⟨u,C,uC⟩ := norm_true_radial_common_limit L e a b (C*B) (C*B/α) R α
    hR ha (mul_nonneg hC B0) he han hbn hab reach
    (fun x hx=>⟨(all x (R₀R.trans_le hx)).1.2,deriv x hx⟩)
  exact ⟨R,R₀R,hR,B,B0,u,C,uC,loc⟩

end
end EMClassification
#print axioms EMClassification.norm_KID_actual_common_skew_limit

