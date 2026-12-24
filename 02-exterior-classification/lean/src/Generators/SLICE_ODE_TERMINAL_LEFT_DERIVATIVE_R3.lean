import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter Metric
open scoped Topology
namespace EMClassification

/-- Taking the finite limit of a confined slice integral curve preserves
    its left derivative. No differentiability at the terminal point is
    required before gluing local solutions. -/
theorem horizon_slice_ode_terminal_left_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f df : ℝ → E) {a b : ℝ} (hab : a < b) (w : E)
    (hf : Tendsto f (𝓝[Ioo a b] b) (𝓝 (f b)))
    (hdf : Tendsto df (𝓝[Ioo a b] b) (𝓝 w))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (df t) t) :
    HasDerivWithinAt f w (Ioo a b) b := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp : b ∉ Ioo a b)).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let g := fun t => f t - (t-b) • w
  have hG : Tendsto g (𝓝[Ioo a b] b) (𝓝 (f b)) := by
    have hlin : Continuous (fun t : ℝ => (t-b) • w) :=
      (continuous_id.sub continuous_const).smul continuous_const
    simpa only [sub_self,zero_smul,sub_zero] using
      hf.sub (hlin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hbnd := Metric.tendsto_nhds.mp hdf (ε/2) (by positivity)
  obtain ⟨U,hUb,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hbnd
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp hUb
  have h₀ : ∀ y ∈ Ioo a b, dist y b < δ → dist (slope f b y) w < ε := by
    intro y hy hyδ
    have hDer (t : ℝ) (ht : t ∈ Ico y b) : HasDerivAt g (df t-w) t := by
      have heq : (f - fun x : ℝ => (x-b) • w) = g := by funext x; rfl
      rw [← heq]
      simpa only [one_smul] using (hd t ⟨hy.1.trans_le ht.1,ht.2⟩).sub
        (((hasDerivAt_id' t).sub_const b).smul_const w)
    have hBd (t : ℝ) (ht : t ∈ Ico y b) : ‖deriv g t‖ ≤ ε/2 := by
      rw [(hDer t ht).deriv,←dist_eq_norm]
      have hBall : t ∈ ball b δ := by
        simp only [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy.2.le)] at hyδ
        linarith [ht.1]
      exact le_of_lt (hU ⟨hδU hBall,hy.1.trans_le ht.1,ht.2⟩)
    have hEst (z : ℝ) (hz : z ∈ Ico y b) : ‖g z-g y‖ ≤ (ε/2)*(z-y) := by
      have h := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t ht => (hDer t ht).differentiableAt) hBd (convex_Ico y b)
        ⟨le_rfl,hy.2⟩ hz
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz.1)] using h
    have hzEv : ∀ᶠ z in 𝓝[Ioo a b] b, z ∈ Ico y b :=
      (eventually_ge_nhds hy.2).filter_mono nhdsWithin_le_nhds |>.and
        (mem_of_superset self_mem_nhdsWithin (fun z (hz : z ∈ Ioo a b) => hz.2))
    have hNb : (𝓝[Ioo a b] b).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ioo hab.ne]
      exact ⟨hab.le,le_rfl⟩
    let _ := hNb
    have hr := ((continuous_const.mul (continuous_id.sub continuous_const) :
      Continuous (fun z : ℝ => (ε/2)*(z-y))).continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Ioo a b) (a := b))
    have hL : ‖f b-g y‖ ≤ (ε/2)*(b-y) :=
      le_of_tendsto_of_tendsto (hG.sub_const (g y)).norm hr (hzEv.mono hEst)
    have he : slope f b y - w = (y-b)⁻¹ • (g y-f b) := by
      rw [slope_def_module]
      rw [show g y-f b = (f y-f b)-(y-b) • w from by dsimp [g]; abel]
      simp only [smul_sub,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hy.2.ne),one_smul]
    rw [dist_eq_norm,he,norm_smul,norm_inv,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hy.2.le),neg_sub,norm_sub_rev]
    calc
      _ ≤ (b-y)⁻¹ * ((ε/2)*(b-y)) := mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr (sub_nonneg.mpr hy.2.le))
      _ = ε/2 := by field_simp [sub_ne_zero.mpr hy.2.ne']
      _ < ε := by linarith
  have hev : ∀ᶠ y in 𝓝[Ioo a b] b, dist y b < δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds b hδ)
  have hInterior : ∀ᶠ y in 𝓝[Ioo a b] b, y ∈ Ioo a b := self_mem_nhdsWithin
  exact (hInterior.and hev).mono fun y hy => h₀ y hy.1 hy.2

end EMClassification
#print axioms EMClassification.horizon_slice_ode_terminal_left_derivative