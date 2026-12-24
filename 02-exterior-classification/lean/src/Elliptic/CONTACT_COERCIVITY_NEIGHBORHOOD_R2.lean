import TOD2_WEDGE_UNIFORM_ANGLE_R3
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform continuation of the positive contact quadratic in the
original variables (not the possibly discontinuous normalized
charge rotation). This is the compact-sphere/Young step before
applying the actual local supersolution estimate. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem positiveOnCompact_uniform_near
    {P V : Type*} [PseudoMetricSpace P] [PseudoMetricSpace V]
    (Q : P → V → ℝ) (p : P) (K : Set V) (hK : IsCompact K) (hne : K.Nonempty)
    (hC : ∀ v ∈ K, ContinuousAt (Function.uncurry Q) (p,v))
    (hPos : ∀ v ∈ K, 0 < Q p v) :
    ∃ e > 0, ∃ c > 0, ∀ z : P, dist z p < e → ∀ v ∈ K, c ≤ Q z v := by
  classical
  have hf : ContinuousOn (Q p) K := by
    intro v hv
    have h : ContinuousAt (Function.uncurry Q ∘ fun u : V => (p,u)) v :=
      (hC v hv).comp (continuous_const.prodMk continuous_id).continuousAt
    exact h.continuousWithinAt
  obtain ⟨v₀,hv₀,hMin⟩ := hK.exists_isMinOn hne hf
  let c := Q p v₀/2
  have hc : 0 < c := half_pos (hPos _ hv₀)
  have hBelow (v : K) : c < Q p v := by
    have h : Q p v₀ ≤ Q p v := hMin v.property
    dsimp only [c]
    linarith only [h,hPos v₀ hv₀]
  have hBox (v : K) : ∃ r > 0, Metric.ball (p,v.val) r ⊆
      {w : P×V | c < Q w.1 w.2} := by
    exact Metric.mem_nhds_iff.mp ((hC v.val v.property).eventually (Ioi_mem_nhds (hBelow v)))
  choose r hr hR using hBox
  let U := fun v : K => Metric.ball v.val (r v)
  have hCover : K ⊆ ⋃ v, U v := by
    intro v hv
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball_self (hr ⟨v,hv⟩)⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hCover
  obtain ⟨e,he,hE⟩ := original_finite_positive_lower S r
  refine ⟨e,he,c,hc,?_⟩
  intro z hz v hv
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hS hv)
  obtain ⟨hws,hwv⟩ := mem_iUnion.mp hw
  have hx : (z,v) ∈ Metric.ball (p,w.val) (r w) := by
    change dist (z,v) (p,w.val) < r w
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hz.trans_le (hE w hws (hr w)),hwv⟩
  exact (hR w hx).le

theorem contactQuadratic_near_coercive
    {P E : Type*} [PseudoMetricSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : P → E → ℝ) (p : P) (W : Set E)
    (hCompact : IsCompact (W ∩ Metric.sphere 0 1)) (hne : (W ∩ Metric.sphere 0 1).Nonempty)
    (hC : ∀ u ∈ W, ‖u‖=1 → ContinuousAt (Function.uncurry Q) (p,u))
    (hPos : ∀ u ∈ W, ‖u‖=1 → 0 < Q p u)
    (hNorm : ∀ u ∈ W, u ≠ 0 → ‖u‖⁻¹ • u ∈ W)
    (hHom : ∀ z u (r : ℝ), Q z (r • u) = r^2*Q z u)
    (hZero : ∀ z, Q z 0=0) :
    ∃ e > 0, ∃ c > 0, ∀ z : P, dist z p < e → ∀ u ∈ W, c*‖u‖^2 ≤ Q z u := by
  have hv (u : E) (hu : u ∈ W ∩ Metric.sphere 0 1) : ‖u‖=1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using hu.2
  obtain ⟨e,he,c,hc,hLower⟩ := positiveOnCompact_uniform_near Q p (W ∩ Metric.sphere 0 1)
    hCompact hne (fun u hu => hC u hu.1 (hv u hu)) (fun u hu => hPos u hu.1 (hv u hu))
  refine ⟨e,he,c,hc,?_⟩
  intro z hz u hu
  by_cases hh : u=0
  · rw [hh,hZero]
    simp
  · let v := ‖u‖⁻¹ • u
    have hN : 0 < ‖u‖ := norm_pos_iff.mpr hh
    have hv₀ : ‖v‖=1 := by
      change ‖‖u‖⁻¹ • u‖=1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
    have hV : v ∈ W ∩ Metric.sphere 0 1 := ⟨hNorm u hu hh,by simpa only [Metric.mem_sphere,dist_zero_right]⟩
    have hu' : ‖u‖ • v=u := by
      change ‖u‖ • (‖u‖⁻¹ • u)=u
      rw [smul_smul,mul_inv_cancel₀ hN.ne',one_smul]
    have h := mul_le_mul_of_nonneg_left (hLower z hz v hV) (sq_nonneg ‖u‖)
    rw [←hHom z v ‖u‖,hu'] at h
    linarith only [h]

theorem contactYoung_negative_remainder
    (J c B u v : ℝ) (hc : 0<c) (hJ : c*u^2-B*u*v ≤ J) :
    -(B^2/(4*c))*v^2 ≤ J := by
  have h := sq_nonneg (u-(B/(2*c))*v)
  have hh := mul_nonneg hc.le h
  have hEq : c*(u-(B/(2*c))*v)^2 =
      c*u^2-B*u*v+(B^2/(4*c))*v^2 := by
    field_simp
    ring
  rw [hEq] at hh
  linarith only [hJ,hh]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.positiveOnCompact_uniform_near
#print axioms EMClassification.Tod4.contactQuadratic_near_coercive
#print axioms EMClassification.Tod4.contactYoung_negative_remainder