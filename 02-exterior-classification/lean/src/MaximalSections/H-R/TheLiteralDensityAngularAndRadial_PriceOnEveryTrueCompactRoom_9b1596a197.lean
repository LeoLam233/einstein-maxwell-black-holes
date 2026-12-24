import C30RTod5TheDensityCorrectedClockDerivativeReadsTheActualGaussianBasisAndTheSameScaledPhysicalCoframeR3

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap WedgeEdge
open Tod3.ChartCovariance
noncomputable section
set_option autoImplicit false
local notation "E" => (ℝ×ℝ)
local notation "N" => C30RTod5GaussianChartModel

/-- Uniform scale control for the very physical columns occurring in
the C⁰ error transfer. The dΓ term is controlled without removing it. -/
theorem c30rTod5_the_actual_density_clock_frame_has_uniform_native_column_lengths_on_a_fixed_positive_scale_room
    (Γ x σ a b G M:ℝ)(ap:0<a)(ax:a≤x)(xb:x≤b)(Gp:0<Γ)(GB:Γ≤G)
    (s₂:σ^2=1)(M0:0≤M)(D:E→L[ℝ]ℝ)(W:E)(hD:‖D‖≤M)(hW:‖W‖≤M) :
    let C:=1+2/a+G*b+b*M*(1+2*M)+(1+2*M)
    let L:=c30rTod5ActualDensityClockGaussianFrame Γ x σ D W
    let J:=c30rTod5ReadActualNativeGaussianPhase.comp L
    0<C ∧ ∀u:N,∀i:Ix4,|(J u).ofLp i|≤(‖c30rTod5ReadActualNativeGaussianPhase‖*C)*‖u‖ := by
  intro C L J
  have xp:0<x:=ap.trans_le ax
  have bp:0<b:=xp.trans_le xb
  have Gp':0<G:=Gp.trans_le GB
  have Cp:0<C:=by dsimp only [C];positivity
  have sign:|σ|=1:=by
    have e:|σ|^2=1:=(sq_abs σ).trans s₂
    have q:(|σ|-1)*(|σ|+1)=0:=by nlinarith only [e]
    exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right (by positivity))
  refine ⟨Cp,?_⟩
  intro u i
  let t:=σ*u.1+u.2.1
  let w:=u.2.2-t • W
  have hu:‖u.1‖≤‖u‖:=le_max_left _ _
  have hr:‖u.2.1‖≤‖u‖:=(le_max_left _ _).trans (le_max_right _ _)
  have hy:‖u.2.2‖≤‖u‖:=(le_max_right _ _).trans (le_max_right _ _)
  have tB:|t|≤2*‖u‖:=by
    calc
      _≤|σ*u.1|+|u.2.1|:=abs_add_le _ _
      _=‖u.1‖+‖u.2.1‖:=by rw [abs_mul,sign,one_mul,←Real.norm_eq_abs,←Real.norm_eq_abs]
      _≤_:=by linarith only [hu,hr]
  have wB:‖w‖≤(1+2*M)*‖u‖:=by
    have Z:‖t • W‖≤(2*‖u‖)*M:=by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul tB hW (norm_nonneg _) (by positivity)
    exact (norm_sub_le _ _).trans (show ‖u.2.2‖+‖t • W‖≤_ by nlinarith only [hy,Z])
  have dB:|D w|≤M*((1+2*M)*‖u‖):=by
    rw [←Real.norm_eq_abs]
    exact (D.le_opNorm w).trans (mul_le_mul hD wB (norm_nonneg _) M0)
  have Lread:L u=(t/x,Γ*x*u.2.1+x*D w,w):=
    c30rTod5_the_actual_scaled_density_frame_reads_its_true_three_gaussian_columns Γ x σ D W u
  have bt:‖t/x‖≤(2/a)*‖u‖:=by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos xp]
    calc
      _≤2*‖u‖/x:=(div_le_div_iff_of_pos_right xp).mpr tB
      _≤2*‖u‖/a:=div_le_div_of_nonneg_left (by positivity) ap ax
      _=_:=by ring
  have br:‖Γ*x*u.2.1+x*D w‖≤(G*b+b*M*(1+2*M))*‖u‖:=by
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (Γ*x),abs_of_pos (mul_pos Gp xp),abs_mul x,abs_of_pos xp,←Real.norm_eq_abs]
    have s1:Γ*x*‖u.2.1‖≤G*b*‖u‖:=
      mul_le_mul (mul_le_mul GB xb xp.le Gp'.le) hr (norm_nonneg _) (by positivity)
    have s2:x*|D w|≤b*(M*((1+2*M)*‖u‖)):=mul_le_mul xb dB (abs_nonneg _) bp.le
    nlinarith only [s1,s2]
  have tC:2/a≤C:=by
    dsimp only [C]
    have H:0≤G*b+b*M*(1+2*M)+(1+2*M):=by positivity
    linarith only [H]
  have rC:G*b+b*M*(1+2*M)≤C:=by dsimp only [C];nlinarith only [div_nonneg zero_le_two ap.le,M0,bp.le]
  have wC:1+2*M≤C:=by
    dsimp only [C]
    have H:0≤G*b+b*M*(1+2*M):=by positivity
    linarith only [H,div_nonneg zero_le_two ap.le]
  have lb:‖L u‖≤C*‖u‖:=by
    rw [Lread,Prod.norm_def,Prod.norm_def]
    exact max_le (bt.trans (mul_le_mul_of_nonneg_right tC (norm_nonneg _)))
      (max_le (br.trans (mul_le_mul_of_nonneg_right rC (norm_nonneg _))) (wB.trans (mul_le_mul_of_nonneg_right wC (norm_nonneg _))))
  have jB:‖J u‖≤‖c30rTod5ReadActualNativeGaussianPhase‖*(C*‖u‖):=
    ((c30rTod5ReadActualNativeGaussianPhase).le_opNorm (L u)).trans (mul_le_mul_of_nonneg_left lb (norm_nonneg _))
  exact (PiLp.norm_apply_le (J u) i).trans (jB.trans_eq (mul_assoc _ _ _).symm)

theorem c30rTod5_the_actual_density_diagonal_spatial_block_has_its_literal_uniform_product_norm_lower_bound
    (Γ m:ℝ)(mp:0<m)(gp:m≤Γ)(γ:E→L[ℝ]E→L[ℝ]ℝ)
    (ga:∀w:E,m*‖w‖^2≤γ w w)(w:ℝ×E) :
    m*‖w‖^2≤Γ*w.1^2+γ w.2 w.2:=by
  have H:=ga w.2
  have P:0≤γ w.2 w.2:=(mul_nonneg mp.le (sq_nonneg _)).trans H
  have K:m*w.1^2≤Γ*w.1^2:=mul_le_mul_of_nonneg_right gp (sq_nonneg _)
  rw [Prod.norm_def,Real.norm_eq_abs]
  rcases le_total |w.1| ‖w.2‖ with h|h
  · rw [max_eq_right h]
    exact H.trans (le_add_of_nonneg_left (mul_nonneg (mp.le.trans gp) (sq_nonneg _)))
  · rw [max_eq_left h,sq_abs]
    exact K.trans (le_add_of_nonneg_right P)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_density_clock_frame_has_uniform_native_column_lengths_on_a_fixed_positive_scale_room
#print axioms EMClassification.Tod4.c30rTod5_the_actual_density_diagonal_spatial_block_has_its_literal_uniform_product_norm_lower_bound
