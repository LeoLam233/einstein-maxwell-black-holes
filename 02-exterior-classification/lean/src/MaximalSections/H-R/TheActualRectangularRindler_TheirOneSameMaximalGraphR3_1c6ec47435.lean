import C30RTod5TheActualScaledPositiveOldEndGetsIndependentTrueRadialAndAngularComparisonWallsWithoutAWidthApertureCycle
import C30RTod5TheRetainedPhysicalWeightUsesItsActualMaximalNormalCharts

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The fixed true normalized box contains the same old maximal graph.
At a corner of its artificial comparison boundary we use the
vanishing weight, not the angle there. All three true spatial slopes
vanish at the actual center. This consumes local maximality of the
same graph's measured normal in its own true chart, not a stationary
one manufactured from the nonstationary scaled metric. -/
theorem c30rTod5_the_true_radial_and_both_angular_walls_pay_uniform_interior_measured_angle_on_the_actual_maximal_graph_without_any_boundary_angle
    (H cr ca a b C L:ℝ)(H0:0≤H)(crp:0<cr)(cap:0<ca)
    (a0:0≤a)(b0:0≤b)(C0:0≤C)(L0:0<L):
    let R:=1+(2*H+2)/cr
    let A:=1+(2*H+2)/ca
    ∃ M≥1,∀{Y:Type*}[TopologicalSpace Y]
      (u v ℓ p q:Y→ℝ)(uC:Continuous u)(ellC:Continuous ℓ)(pC:Continuous p)(qC:Continuous q),
      let K:={x:Y| |ℓ x|≤R ∧ |p x|≤A ∧ |q x|≤A}
      let wr:=c30rTod5CenteredRealFixedLogOrAngleWall cr
      let wa:=c30rTod5CenteredRealFixedLogOrAngleWall ca
      let sig:=fun x=>u x+H+1-wr (ℓ x)-wa (p x)-wa (q x)
      IsCompact K → ContinuousOn v K → (∀x,1≤v x) →
      (∀x∈K,|u x|≤H) →
      (∀x∈interior K,0<sig x→Nonempty (C30RLead14OriginalWeightChart sig v x a b C L)) →
      ∀x∈K,ℓ x=0→p x=0→q x=0→v x≤M:=by
  intro R A
  let H₀:=2*H+1
  have Bp:1≤H₀:=by dsimp only [H₀];linarith only [H0]
  let z:=(3/32:ℝ)*(L^((1/2):ℝ))^2
  have zp:0<z:=mul_pos (by norm_num) (sq_pos_of_pos (Real.rpow_pos_of_pos L0 _))
  let d:=c30rLead14OriginalWeightedConstant a b C L*(H₀^2+H₀)
  have dp:0≤d:=mul_nonneg
    (c30rLead14_original_graph_universal_weight_constant_nonnegative a b C L a0 b0 C0 L0)
    (add_nonneg (sq_nonneg _) (zero_le_one.trans Bp))
  let μ:=8+(d+1)/z
  have mu:8≤μ:=le_add_of_nonneg_right (div_nonneg (add_nonneg dp zero_le_one) zp.le)
  have choice:d<(3/32:ℝ)*μ*(L^((1/2):ℝ))^2:=by
    rw [show (3/32:ℝ)*μ*(L^((1/2):ℝ))^2=z*μ by dsimp only [z];ring]
    rw [show z*μ=z*8+d+1 by dsimp only [μ];field_simp [zp.ne'] <;>ring]
    linarith only [zp]
  let M:=Real.exp (Real.log (max 2 1)+μ*(Real.log H₀-Real.log 1))
  have M1:1≤M:=Real.one_le_exp (add_nonneg
    (Real.log_nonneg (le_max_right _ _))
    (mul_nonneg ((show (0:ℝ)≤8 by norm_num).trans mu) (sub_nonneg.mpr (Real.log_le_log zero_lt_one Bp))))
  refine ⟨M,M1,?_⟩
  intro Y _ u v ℓ p q uC ec pc qc K wr wa sig Kc vc vp height Chart x hx xℓ xp xq
  obtain ⟨_,_,sr,sa,_,_,_,_,center,edge⟩:=
    c30rTod5_actual_old_wall_uses_independent_radial_and_angular_widths_and_has_zero_physical_spatial_slope_at_its_center
      H cr ca H0 crp cap
  have wpos (c:ℝ)(cp:0≤c)(l:ℝ):0≤c30rTod5CenteredRealFixedLogOrAngleWall c l:=by
    change 0≤c*Real.sqrt ((l-0)^2+(1:ℝ)^2)-c
    have s:1≤Real.sqrt ((l-0)^2+(1:ℝ)^2):=calc
      1=Real.sqrt (1:ℝ):=Real.sqrt_one.symm
      _≤_:=Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (l-0)])
    exact sub_nonneg.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left s cp)
  have co:Continuous sig:=
    (((uC.add continuous_const).add continuous_const).sub (sr.continuous.comp ec)).sub
      (sa.continuous.comp pc) |>.sub (sa.continuous.comp qc)
  have upper (y:Y)(hy:y∈K):sig y≤H₀:=by
    have h: u y≤H:=(abs_le.mp (height y hy)).2
    have h₁:=wpos cr crp.le (ℓ y)
    have h₂:=wpos ca cap.le (p y)
    have h₃:=wpos ca cap.le (q y)
    dsimp only [sig,H₀,wr,wa]
    linarith only [h,h₁,h₂,h₃]
  have side (y:Y)(hy:y∈K\interior K)(hp:0<sig y):v y≤1:=by
    have sizes:R≤|ℓ y|∨A≤|p y|∨A≤|q y|:=by
      by_contra bad
      push_neg at bad
      have H₁ : ∀ᶠ z in 𝓝 y, |ℓ z|<R :=
        (isOpen_lt ec.abs (continuous_const : Continuous (fun _ :Y=>R))).eventually_mem bad.1
      have H₂ : ∀ᶠ z in 𝓝 y, |p z|<A :=
        (isOpen_lt pc.abs (continuous_const : Continuous (fun _ :Y=>A))).eventually_mem bad.2.1
      have H₃ : ∀ᶠ z in 𝓝 y, |q z|<A :=
        (isOpen_lt qc.abs (continuous_const : Continuous (fun _ :Y=>A))).eventually_mem bad.2.2
      apply hy.2
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [H₁,H₂,H₃] with z Z₁ Z₂ Z₃
      exact ⟨Z₁.le,Z₂.le,Z₃.le⟩
    have e:sig y≤ -1:=edge (u y) (ℓ y) (p y) (q y) (height y hy.1) sizes
    exfalso
    linarith only [hp,e]
  have here:1≤sig x:=by
    dsimp only [sig];rw [xℓ,xp,xq]
    exact center (u x) (height x hx)
  exact c30rTod5_the_true_maximal_section_reuses_its_own_physical_boundary_angle_on_any_retained_compact_piece
    K Kc sig v co vc a b C L H₀ μ 1 1 a0 b0 C0 L0 mu zero_lt_one le_rfl choice upper vp side Chart x hx here

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_radial_and_both_angular_walls_pay_uniform_interior_measured_angle_on_the_actual_maximal_graph_without_any_boundary_angle
